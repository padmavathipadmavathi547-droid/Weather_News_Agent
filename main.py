#!/usr/bin/env python3
"""
Weather and News Agent  (single file, Python 3.9+, standard library only)

Flow
  1. Fetch live weather for the exact coordinates below  (Open-Meteo, no API key)
  2. Fetch top international and Indian headlines (RSS)
  3. Build a clean, professional HTML mail (tables only, no emojis)
  4. Wait for the exact target time (scheduled runs)
  5. Send it through Gmail SMTP

Scheduling is handled by GitHub Actions (.github/workflows/weather-news.yml).

Run:
  python main.py                fetch and send one mail
  python main.py --preview      fetch and print only (no mail, no secrets)
  python main.py --check-smtp   test the Gmail login only

GitHub repository secrets:
  GMAIL_USER, GMAIL_APP_PASSWORD, MAIL_TO
Gmail needs 2-Step Verification enabled and a 16 character App Password
(https://myaccount.google.com/apppasswords). The normal password will not work.
"""

import argparse
import html
import json
import os
import re
import smtplib
import socket
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from dotenv import load_dotenv
load_dotenv()
from datetime import datetime, timedelta
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.utils import formataddr, formatdate, make_msgid

try:
    from zoneinfo import ZoneInfo
except ImportError:  # Python < 3.9
    ZoneInfo = None

# =============================================================================
# CONFIG  (edit this block)
# =============================================================================
LOCATION_NAME = "My Location"          # label shown in the mail
LATITUDE = 11.0168                     # replace with your exact latitude
LONGITUDE = 76.9558                    # replace with your exact longitude
TIMEZONE = "Asia/Kolkata"              # IANA timezone name

# Exact send times, local to TIMEZONE (HH:MM or HH:MM:SS). The workflow starts
# 15 minutes early and the script waits, so keep the cron lines in step.
TARGET_TIMES = ["06:30:00", "17:30:00"]
MAX_WAIT_SECONDS = 1800

# Read from GitHub repository secrets (environment variables).
GMAIL_USER = os.getenv("GMAIL_USER", "").strip()
GMAIL_APP_PASSWORD = os.getenv("GMAIL_APP_PASSWORD", "").strip()
MAIL_TO = os.getenv("MAIL_TO", "").strip()   # comma separated for many
SENDER_NAME = "Weather and News Agent"

# News: each section tries the feeds in order until one works.
NEWS_COUNT = 2
NEWS_FEEDS = {
    "International News": [
        "https://news.google.com/rss/headlines/section/topic/WORLD?hl=en-IN&gl=IN&ceid=IN:en",
        "https://feeds.bbci.co.uk/news/world/rss.xml",
    ],
    "Indian News": [
        "https://news.google.com/rss/headlines/section/topic/NATION?hl=en-IN&gl=IN&ceid=IN:en",
        "https://www.thehindu.com/news/national/feeder/default.rss",
    ],
}

HTTP_TIMEOUT = 30
HTTP_RETRIES = 3
LOG_FILE = "weather_agent.log"
# =============================================================================

OPEN_METEO_URL = "https://api.open-meteo.com/v1/forecast"
AIR_QUALITY_URL = "https://air-quality-api.open-meteo.com/v1/air-quality"
USER_AGENT = "Mozilla/5.0 (weather-news-agent/1.0)"

WMO = {
    0: "Clear sky", 1: "Mainly clear", 2: "Partly cloudy", 3: "Overcast",
    45: "Fog", 48: "Depositing rime fog",
    51: "Light drizzle", 53: "Moderate drizzle", 55: "Dense drizzle",
    56: "Light freezing drizzle", 57: "Dense freezing drizzle",
    61: "Slight rain", 63: "Moderate rain", 65: "Heavy rain",
    66: "Light freezing rain", 67: "Heavy freezing rain",
    71: "Slight snow", 73: "Moderate snow", 75: "Heavy snow", 77: "Snow grains",
    80: "Slight rain showers", 81: "Moderate rain showers", 82: "Violent rain showers",
    85: "Slight snow showers", 86: "Heavy snow showers",
    95: "Thunderstorm", 96: "Thunderstorm with slight hail", 99: "Thunderstorm with heavy hail",
}


# ----------------------------------------------------------------------------
# Utilities
# ----------------------------------------------------------------------------
def tz():
    if ZoneInfo is None:
        return None
    try:
        return ZoneInfo(TIMEZONE)
    except Exception:
        return None


def now_local():
    z = tz()
    return datetime.now(z) if z else datetime.now().astimezone()


def log(msg, level="INFO"):
    line = f"[{now_local().strftime('%Y-%m-%d %H:%M:%S')}] {level:<5} {msg}"
    print(line)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as fh:
            fh.write(line + "\n")
    except OSError:
        pass


def http_get(url, headers=None, timeout=HTTP_TIMEOUT, retries=HTTP_RETRIES):
    """Return the response body as bytes, retrying temporary failures."""
    hdrs = {"User-Agent": USER_AGENT}
    if headers:
        hdrs.update(headers)
    last = None
    for attempt in range(1, retries + 1):
        try:
            req = urllib.request.Request(url, headers=hdrs)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read()
        except urllib.error.HTTPError as exc:
            last = f"HTTP {exc.code}"
        except (urllib.error.URLError, OSError) as exc:
            last = f"Network error: {getattr(exc, 'reason', exc)}"
        if attempt < retries:
            time.sleep(3 * attempt)
    raise RuntimeError(f"{last} from {urllib.parse.urlparse(url).netloc}")


def http_json(url):
    return json.loads(http_get(url, headers={"Accept": "application/json"}).decode("utf-8"))


def compass(deg):
    if deg is None:
        return "-"
    names = ["N", "NNE", "NE", "ENE", "E", "ESE", "SE", "SSE",
             "S", "SSW", "SW", "WSW", "W", "WNW", "NW", "NNW"]
    return names[int((deg % 360) / 22.5 + 0.5) % 16]


def fmt(v, unit="", nd=0):
    if v is None:
        return "-"
    try:
        return f"{float(v):.{nd}f}{unit}"
    except (TypeError, ValueError):
        return f"{v}{unit}"


def aqi_label(aqi):
    if aqi is None:
        return "-"
    for limit, name in ((50, "Good"), (100, "Moderate"), (150, "Unhealthy for sensitive groups"),
                        (200, "Unhealthy"), (300, "Very unhealthy")):
        if aqi <= limit:
            return name
    return "Hazardous"


# ----------------------------------------------------------------------------
# 1. Weather (Open-Meteo)
# ----------------------------------------------------------------------------
def fetch_weather():
    params = {
        "latitude": LATITUDE, "longitude": LONGITUDE, "timezone": TIMEZONE,
        "forecast_days": 2, "wind_speed_unit": "kmh", "temperature_unit": "celsius",
        "current": ",".join([
            "temperature_2m", "relative_humidity_2m", "apparent_temperature", "is_day",
            "precipitation", "weather_code", "cloud_cover", "pressure_msl",
            "wind_speed_10m", "wind_direction_10m", "wind_gusts_10m"]),
        "hourly": ",".join([
            "temperature_2m", "precipitation_probability", "precipitation",
            "weather_code", "wind_speed_10m", "visibility", "uv_index"]),
        "daily": ",".join([
            "weather_code", "temperature_2m_max", "temperature_2m_min",
            "precipitation_sum", "precipitation_probability_max", "uv_index_max",
            "sunrise", "sunset", "wind_speed_10m_max", "wind_gusts_10m_max"]),
    }
    raw = http_json(OPEN_METEO_URL + "?" + urllib.parse.urlencode(params))

    cur = raw["current"]
    hourly = raw["hourly"]
    daily = raw["daily"]

    cur_dt = datetime.fromisoformat(cur["time"]).replace(minute=0, second=0, microsecond=0)
    times = [datetime.fromisoformat(t) for t in hourly["time"]]
    start = next((i for i, t in enumerate(times) if t >= cur_dt), 0)

    next_hours = []
    for i in range(start, min(start + 12, len(times)), 2):
        next_hours.append({
            "time": times[i].strftime("%H:%M"),
            "temp_c": hourly["temperature_2m"][i],
            "rain_probability_pct": hourly["precipitation_probability"][i],
            "rain_mm": hourly["precipitation"][i],
            "condition": WMO.get(hourly["weather_code"][i], "Unknown"),
            "wind_kmh": hourly["wind_speed_10m"][i],
            "visibility_km": None if hourly["visibility"][i] is None else round(hourly["visibility"][i] / 1000, 1),
            "uv_index": hourly["uv_index"][i],
        })

    aqi = {}
    try:
        aq = http_json(AIR_QUALITY_URL + "?" + urllib.parse.urlencode({
            "latitude": LATITUDE, "longitude": LONGITUDE, "timezone": TIMEZONE,
            "current": "us_aqi,pm2_5,pm10"}))
        aqi = aq.get("current", {})
    except Exception as exc:  # air quality is optional
        log(f"Air quality unavailable: {exc}", "WARN")

    wx = {
        "location": LOCATION_NAME,
        "latitude": raw.get("latitude"),
        "longitude": raw.get("longitude"),
        "elevation_m": raw.get("elevation"),
        "observed_at": cur["time"].replace("T", " "),
        "current": {
            "temp_c": cur["temperature_2m"],
            "feels_like_c": cur["apparent_temperature"],
            "humidity_pct": cur["relative_humidity_2m"],
            "condition": WMO.get(cur["weather_code"], "Unknown"),
            "is_day": bool(cur["is_day"]),
            "precipitation_mm": cur["precipitation"],
            "cloud_cover_pct": cur["cloud_cover"],
            "pressure_hpa": cur["pressure_msl"],
            "wind_kmh": cur["wind_speed_10m"],
            "wind_dir": compass(cur["wind_direction_10m"]),
            "gust_kmh": cur["wind_gusts_10m"],
        },
        "next_hours": next_hours,
        "today": {
            "condition": WMO.get(daily["weather_code"][0], "Unknown"),
            "max_c": daily["temperature_2m_max"][0],
            "min_c": daily["temperature_2m_min"][0],
            "rain_total_mm": daily["precipitation_sum"][0],
            "rain_probability_max_pct": daily["precipitation_probability_max"][0],
            "uv_index_max": daily["uv_index_max"][0],
            "sunrise": daily["sunrise"][0][-5:],
            "sunset": daily["sunset"][0][-5:],
            "wind_max_kmh": daily["wind_speed_10m_max"][0],
            "gust_max_kmh": daily["wind_gusts_10m_max"][0],
        },
        "tomorrow": {
            "condition": WMO.get(daily["weather_code"][1], "Unknown"),
            "max_c": daily["temperature_2m_max"][1],
            "min_c": daily["temperature_2m_min"][1],
            "rain_total_mm": daily["precipitation_sum"][1],
            "rain_probability_max_pct": daily["precipitation_probability_max"][1],
            "uv_index_max": daily["uv_index_max"][1],
            "sunrise": daily["sunrise"][1][-5:],
            "sunset": daily["sunset"][1][-5:],
            "wind_max_kmh": daily["wind_speed_10m_max"][1],
            "gust_max_kmh": daily["wind_gusts_10m_max"][1],
        },
        "air_quality": {
            "us_aqi": aqi.get("us_aqi"),
            "category": aqi_label(aqi.get("us_aqi")),
            "pm2_5": aqi.get("pm2_5"),
            "pm10": aqi.get("pm10"),
        },
    }
    return wx


# ----------------------------------------------------------------------------
# 2. News (RSS)
# ----------------------------------------------------------------------------
def parse_feed(data, count):
    items = []
    for item in ET.fromstring(data).iter("item"):
        title = (item.findtext("title") or "").strip()
        link = (item.findtext("link") or "").strip()
        source = (item.findtext("source") or "").strip()
        if source:  # Google News appends " - Source" to titles
            title = title.removesuffix(f" - {source}")
        if title and link.startswith(("https://", "http://")):
            items.append({"title": title, "link": link, "source": source})
        if len(items) == count:
            break
    return items


def fetch_news(urls):
    for url in urls:
        host = urllib.parse.urlparse(url).netloc
        try:
            items = parse_feed(http_get(url), NEWS_COUNT)
            if items:
                for item in items:
                    item["source"] = item["source"] or host.removeprefix("www.").removeprefix("feeds.")
                return items
            log(f"No headlines from {host}")
        except Exception as exc:
            log(f"News feed failed ({host}): {exc}")
    return []


def fetch_all_news():
    return {section: fetch_news(urls) for section, urls in NEWS_FEEDS.items()}


# ----------------------------------------------------------------------------
# 3. Mail template
# ----------------------------------------------------------------------------
def wait_for_network(max_seconds=120):
    """Wait until DNS works again (after Wi-Fi drops or wake-up from sleep)."""
    end = time.time() + max_seconds
    warned = False
    while True:
        try:
            socket.getaddrinfo("smtp.gmail.com", 465)
            return True
        except OSError:
            if not warned:
                log("No internet connection, waiting for it to return...", "WARN")
                warned = True
            if time.time() >= end:
                return False
            time.sleep(3)


def build_report():
    wait_for_network(60)
    log("Fetching weather from Open-Meteo")
    wx = fetch_weather()
    log("Fetching news")
    return {"wx": wx, "news": fetch_all_news(),
            "generated_at": now_local().strftime("%Y-%m-%d %H:%M:%S")}


def _e(v):
    return html.escape(str(v))


def _table(headers, rows, col_widths=None):
    th_style = ("padding:8px 10px;border:1px solid #d9d9d9;background:#f3f4f6;color:#222222;"
                "text-align:left;font-weight:bold;font-size:13px;")
    td_style = "padding:8px 10px;border:1px solid #d9d9d9;color:#333333;font-size:13px;vertical-align:top;"
    out = ['<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
           'style="border-collapse:collapse;margin:0 0 22px 0;">']
    if headers:
        out.append("<tr>")
        for i, h in enumerate(headers):
            w = f' width="{col_widths[i]}"' if col_widths else ""
            out.append(f'<th{w} style="{th_style}">{_e(h)}</th>')
        out.append("</tr>")
    for r in rows:
        out.append("<tr>" + "".join(f'<td style="{td_style}">{_e(c)}</td>' for c in r) + "</tr>")
    out.append("</table>")
    return "".join(out)


def _h(text):
    return (f'<div style="font-size:15px;font-weight:bold;color:#222222;margin:0 0 8px 0;'
            f'padding-bottom:4px;border-bottom:1px solid #d9d9d9;">{_e(text)}</div>')


def current_rows(wx):
    c, aq = wx["current"], wx["air_quality"]
    return [
        ["Condition", c["condition"], "Temperature", fmt(c["temp_c"], " C", 1)],
        ["Feels like", fmt(c["feels_like_c"], " C", 1), "Humidity", fmt(c["humidity_pct"], " %")],
        ["Wind", f"{fmt(c['wind_kmh'], ' km/h')} {c['wind_dir']}", "Gusts", fmt(c["gust_kmh"], " km/h")],
        ["Precipitation", fmt(c["precipitation_mm"], " mm", 1), "Cloud cover", fmt(c["cloud_cover_pct"], " %")],
        ["Pressure", fmt(c["pressure_hpa"], " hPa"),
         "Air quality", f"{fmt(aq['us_aqi'])} ({aq['category']})" if aq["us_aqi"] is not None else "-"],
        ["PM2.5", fmt(aq["pm2_5"], " ug/m3", 1), "PM10", fmt(aq["pm10"], " ug/m3", 1)],
    ]


HOUR_HEADERS = ["Time", "Condition", "Temp", "Rain prob.", "Rain", "Wind", "Visibility", "UV"]


def hour_rows(wx):
    return [[h["time"], h["condition"], fmt(h["temp_c"], " C"), fmt(h["rain_probability_pct"], " %"),
             fmt(h["rain_mm"], " mm", 1), fmt(h["wind_kmh"], " km/h"),
             fmt(h["visibility_km"], " km", 1), fmt(h["uv_index"], "", 1)]
            for h in wx["next_hours"]]


def day_rows(wx):
    def values(d):
        return [
            d["condition"],
            f"{fmt(d['min_c'], ' C', 1)} / {fmt(d['max_c'], ' C', 1)}",
            f"{fmt(d['rain_total_mm'], ' mm', 1)} / {fmt(d['rain_probability_max_pct'], ' %')}",
            f"{fmt(d['wind_max_kmh'], ' km/h')} / {fmt(d['gust_max_kmh'], ' km/h')}",
            fmt(d["uv_index_max"], "", 1),
            f"{d['sunrise']} / {d['sunset']}",
        ]
    labels = ["Condition", "Minimum / Maximum", "Total rain / Peak probability",
              "Peak wind / Peak gust", "UV index (max)", "Sunrise / Sunset"]
    return [list(r) for r in zip(labels, values(wx["today"]), values(wx["tomorrow"]))]


def _news_table(items):
    if not items:
        return ('<p style="font-size:13px;color:#555555;margin:0 0 22px 0;">'
                'Headlines unavailable right now.</p>')
    td = "padding:8px 10px;border:1px solid #d9d9d9;font-size:13px;vertical-align:top;"
    rows = "".join(
        f'<tr><td style="{td}"><a href="{_e(n["link"])}" style="color:#1f4e79;">{_e(n["title"])}</a></td>'
        f'<td width="25%" style="{td}color:#555555;">{_e(n["source"])}</td></tr>'
        for n in items)
    return ('<table role="presentation" cellpadding="0" cellspacing="0" width="100%" '
            f'style="border-collapse:collapse;margin:0 0 22px 0;">{rows}</table>')


def render_html(rep):
    wx = rep["wx"]
    body = (
        '<div style="font-size:20px;font-weight:bold;color:#222222;margin-bottom:4px;">Weather and News Briefing</div>'
        f'<div style="font-size:13px;color:#555555;margin-bottom:20px;">{_e(wx["location"])} '
        f'({wx["latitude"]:.4f}, {wx["longitude"]:.4f}) &nbsp;|&nbsp; Observed {_e(wx["observed_at"])}</div>'
        + _h("Current Conditions")
        + _table(None, current_rows(wx), ["20%", "30%", "20%", "30%"])
        + _h("Next 12 Hours")
        + _table(HOUR_HEADERS, hour_rows(wx))
        + _h("Today and Tomorrow")
        + _table(["Item", "Today", "Tomorrow"], day_rows(wx), ["34%", "33%", "33%"])
        + "".join(_h(section) + _news_table(items) for section, items in rep["news"].items())
        + '<div style="font-size:11px;color:#777777;border-top:1px solid #d9d9d9;padding-top:10px;">'
          f'Weather data: Open-Meteo. Generated {_e(rep["generated_at"])} ({_e(TIMEZONE)}).</div>'
    )
    return ('<!DOCTYPE html><html><head><meta charset="utf-8"></head>'
            '<body style="margin:0;padding:0;background:#ffffff;">'
            '<div style="max-width:680px;margin:0 auto;padding:24px;font-family:Arial,Helvetica,sans-serif;">'
            + body + "</div></body></html>")


def render_text(rep):
    wx = rep["wx"]
    lines = [
        "WEATHER AND NEWS BRIEFING",
        f"{wx['location']} ({wx['latitude']:.4f}, {wx['longitude']:.4f})  Observed {wx['observed_at']}",
        "", "CURRENT CONDITIONS",
    ]
    for r in current_rows(wx):
        lines.append(f"  {r[0]}: {r[1]} | {r[2]}: {r[3]}")
    lines += ["", "NEXT 12 HOURS", "  " + " | ".join(HOUR_HEADERS)]
    lines += ["  " + " | ".join(r) for r in hour_rows(wx)]
    lines += ["", "TODAY AND TOMORROW"]
    lines += [f"  {label}: {a} | {b}" for label, a, b in day_rows(wx)]
    for section, items in rep["news"].items():
        lines += ["", section.upper()]
        if not items:
            lines.append("  Headlines unavailable right now.")
        for n in items:
            lines += [f"  - {n['title']} ({n['source']})", f"    {n['link']}"]
    lines += ["", f"Weather data: Open-Meteo. Generated {rep['generated_at']}."]
    return "\n".join(lines)


# ----------------------------------------------------------------------------
# 4. Mail delivery (Gmail SMTP)
# ----------------------------------------------------------------------------
def recipients():
    return [r.strip() for r in MAIL_TO.split(",") if r.strip()]


EMAIL_RE = re.compile(r"^[^@\s,;]+@[^@\s,;]+\.[^@\s,;]+$")


def check_mail_config():
    problems = []
    if not EMAIL_RE.match(GMAIL_USER):
        problems.append("sender Gmail address not provided")
    if not GMAIL_APP_PASSWORD:
        problems.append("Gmail App Password not provided")
    rc = recipients()
    if not rc or not all(EMAIL_RE.match(r) for r in rc):
        problems.append("receiver address(es) not provided or invalid")
    return problems


def smtp_connect():
    ctx = ssl.create_default_context()
    server = smtplib.SMTP_SSL("smtp.gmail.com", 465, context=ctx, timeout=HTTP_TIMEOUT)
    server.login(GMAIL_USER, GMAIL_APP_PASSWORD.replace(" ", ""))
    return server


def send_mail(subject, html_body, text_body, retries=3):
    problems = check_mail_config()
    if problems:
        raise RuntimeError("; ".join(problems))
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = formataddr((SENDER_NAME, GMAIL_USER))
    msg["To"] = ", ".join(recipients())
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid()
    msg.attach(MIMEText(text_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    last = None
    for attempt in range(1, retries + 1):
        try:
            wait_for_network(90)
            with smtp_connect() as server:
                server.sendmail(GMAIL_USER, recipients(), msg.as_string())
            log(f"Mail sent to {', '.join(recipients())}")
            return
        except smtplib.SMTPAuthenticationError:
            raise RuntimeError("Gmail rejected the login. Use a 16 character App Password "
                               "(2-Step Verification must be on).") from None
        except Exception as exc:
            last = exc
            log(f"Send attempt {attempt}/{retries} failed: {exc}", "WARN")
            time.sleep(3 * attempt)
    raise RuntimeError(f"Mail could not be sent: {last}")


def deliver(rep):
    c = rep["wx"]["current"]
    subject = (f"Weather and News Briefing - {rep['wx']['location']} - "
               f"{now_local().strftime('%d %b %Y %H:%M')} - {c['condition']}, {fmt(c['temp_c'], ' C')}")
    send_mail(subject, render_html(rep), render_text(rep))


# ----------------------------------------------------------------------------
# 5. Precise timing
# ----------------------------------------------------------------------------
def parse_time(s):
    s = s.strip()
    for f in ("%H:%M:%S", "%H:%M"):
        try:
            return datetime.strptime(s, f).time()
        except ValueError:
            continue
    raise ValueError(f"Invalid time '{s}'. Use HH:MM or HH:MM:SS (24 hour).")


def next_run(times, now):
    cands = []
    for s in times:
        tm = parse_time(s)
        for day in (0, 1):
            d = (now + timedelta(days=day)).date()
            cands.append(datetime.combine(d, tm, tzinfo=now.tzinfo))
    return min(c for c in cands if c > now)


def wait_until(target):
    """Sleep in short steps until the target time, converging precisely."""
    while True:
        remaining = (target - now_local()).total_seconds()
        if remaining <= 0:
            return
        time.sleep(min(30.0, remaining / 2) if remaining > 0.002 else 0.0005)


def wait_for_target():
    """Only scheduled runs wait; manual and local runs send immediately."""
    if os.getenv("GITHUB_EVENT_NAME") != "schedule":
        return
    now = now_local()
    target = next_run(TARGET_TIMES, now)
    if (target - now).total_seconds() > MAX_WAIT_SECONDS:
        log("Run started after the target time, sending now", "WARN")
        return
    log(f"Waiting until {target.strftime('%H:%M:%S')}")
    wait_until(target)


# ----------------------------------------------------------------------------
# 6. Commands
# ----------------------------------------------------------------------------
def cmd_send():
    problems = check_mail_config()
    if problems:  # fail early, before waiting
        raise RuntimeError("; ".join(problems))
    wait_for_target()
    deliver(build_report())  # fetched after the wait, so the data is fresh


def cmd_preview():
    print(render_text(build_report()))


def cmd_smtp():
    problems = check_mail_config()
    if problems:
        raise RuntimeError("; ".join(problems))
    try:
        smtp_connect().quit()
    except smtplib.SMTPAuthenticationError:
        raise RuntimeError("Login rejected. Use a 16 character Google App Password.") from None
    log("Gmail SMTP login OK")


def main():
    parser = argparse.ArgumentParser(description="Weather and News Agent")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--preview", action="store_true", help="print a report, no mail")
    group.add_argument("--check-smtp", action="store_true", help="test the Gmail login")
    args = parser.parse_args()

    try:
        if args.preview:
            cmd_preview()
        elif args.check_smtp:
            cmd_smtp()
        else:
            cmd_send()
    except Exception as exc:
        log(str(exc), "ERROR")
        sys.exit(1)  # marks the GitHub Actions run as failed


if __name__ == "__main__":
    main()