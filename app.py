"""
CivicEye - Crowdsourced Civic Issue Reporting Platform
Final Year BTech Project | Streamlit + SQLite + PyDeck + Folium

Ye ek hi file mein poori website hai.
Run locally:   streamlit run app.py
Demo logins:   admin / admin123  (admin)      demo / demo123  (citizen)

Sections:
  1. CONFIG    - categories, departments, SLA, zones, points, translations
  2. UTILS     - password hashing, Haversine distance, AI category, priority, SLA, image/GPS
  3. DATABASE  - SQLite tables: users, issues, upvotes, comments, status_history, notifications
  4. UI        - Streamlit pages
"""

import hashlib
import io
import json
import math
import os
import random
import re
import secrets
import sqlite3
import sys
from contextlib import closing
from datetime import datetime, timedelta, timezone

import pandas as pd
import pydeck as pdk
import streamlit as st
from PIL import Image, ImageOps

# Optional: click-on-map location picker (works if folium + streamlit-folium are installed)
try:
    import folium
    from streamlit_folium import st_folium
    HAS_FOLIUM = True
except ImportError:
    HAS_FOLIUM = False



# ############################################################################
# 1. CONFIG
# ############################################################################
APP_NAME = "CivicEye"
TAGLINE = "Report it. Track it. Fix it."

DEFAULT_LOCATION = (28.6139, 77.2090)  # New Delhi (lat, lon)

# category -> department, SLA (days to resolve), icon
CATEGORIES = {
    "Pothole / Road Damage":          {"dept": "Public Works Dept (PWD)",        "sla": 7,  "icon": "🕳️"},
    "Garbage / Sanitation":           {"dept": "Sanitation Dept",                "sla": 2,  "icon": "🗑️"},
    "Streetlight":                    {"dept": "Electricity Dept",               "sla": 3,  "icon": "💡"},
    "Water Leakage / Drainage":       {"dept": "Water & Sewerage Board",         "sla": 3,  "icon": "🚰"},
    "Stray Animals":                  {"dept": "Animal Control Cell",            "sla": 5,  "icon": "🐕"},
    "Illegal Parking / Encroachment": {"dept": "Traffic Police / Enforcement",   "sla": 2,  "icon": "🚗"},
    "Fallen Tree / Park Maintenance": {"dept": "Horticulture Dept",              "sla": 4,  "icon": "🌳"},
    "Other":                          {"dept": "General Administration",         "sla": 10, "icon": "📌"},
}

STATUSES = ["Reported", "Acknowledged", "In Progress", "Resolved", "Rejected"]
OPEN_STATUSES = ["Reported", "Acknowledged", "In Progress"]
SEVERITIES = ["Low", "Medium", "High", "Critical"]
SEVERITY_WEIGHT = {"Low": 1, "Medium": 2, "High": 3, "Critical": 4}

STATUS_COLORS = {
    "Reported": "#E53935", "Acknowledged": "#FB8C00", "In Progress": "#F9A825",
    "Resolved": "#43A047", "Rejected": "#757575",
}
STATUS_RGB = {k: [int(v[i:i + 2], 16) for i in (1, 3, 5)] for k, v in STATUS_COLORS.items()}

# Zones/wards: issue gets assigned to the nearest zone centre automatically
ZONES = {
    "Central Zone": (28.6328, 77.2197),
    "North Zone": (28.7041, 77.1025),
    "South Zone": (28.5355, 77.2100),
    "East Zone": (28.6280, 77.2950),
    "West Zone": (28.6519, 77.0900),
    "New Delhi Zone": (28.5900, 77.1900),
}

# Keyword based "AI" auto-categorisation (description padh ke category suggest karta hai)
CATEGORY_KEYWORDS = {
    "Pothole / Road Damage": ["pothole", "road", "crack", "gaddha", "gadda", "sadak", "speed breaker", "footpath", "manhole"],
    "Garbage / Sanitation": ["garbage", "trash", "waste", "kachra", "kooda", "dustbin", "dump", "smell", "litter", "badbu"],
    "Streetlight": ["light", "streetlight", "lamp", "dark", "bulb", "andhera", "batti"],
    "Water Leakage / Drainage": ["water", "leak", "pipe", "drain", "sewage", "nali", "flood", "waterlogging", "overflow", "paani"],
    "Stray Animals": ["dog", "cow", "stray", "animal", "monkey", "kutta", "bull", "saand", "bandar"],
    "Illegal Parking / Encroachment": ["parking", "encroach", "hawker", "blocked", "vendor", "illegal", "kabza"],
    "Fallen Tree / Park Maintenance": ["tree", "branch", "park", "ped", "garden", "grass", "fallen"],
}

# Urgency detection: ye words description mein ho to severity badhane ka suggestion
URGENT_KEYWORDS = ["accident", "injur", "danger", "khatra", "child", "bachche", "school", "hospital", "electric",
                   "current", "shock", "fire", "aag", "collapse", "death", "open manhole", "live wire", "emergency"]

# Gamification
POINTS = {"report": 10, "comment": 2, "upvote_given": 1, "issue_resolved": 20}
BADGES = [  # (min points, badge)
    (0, "🌱 Newcomer"),
    (30, "🔍 Spotter"),
    (100, "🦸 Civic Hero"),
    (250, "🏆 City Champion"),
]

MAX_REPORTS_PER_HOUR = 5        # spam prevention
DUPLICATE_RADIUS_M = 150         # same category issue within this distance = possible duplicate
MAX_IMAGE_MB = 8

# --------------------------------------------------------------------------
# Translations (English / Hindi)
# --------------------------------------------------------------------------
T = {
    "en": {
        "home": "🏠 Home", "report": "📢 Report Issue", "map": "🗺️ Explore Map", "issues": "📋 All Issues",
        "track": "🔎 Track Issue", "analytics": "📊 Analytics", "profile": "👤 My Profile",
        "leaderboard": "🏆 Leaderboard", "admin": "🛠️ Admin Panel", "about": "ℹ️ About",
        "login": "Login", "signup": "Sign up", "logout": "Logout", "username": "Username",
        "password": "Password", "full_name": "Full name", "welcome": "Welcome",
        "need_login": "Please login from the sidebar to use this feature.",
        "hero": "Potholes, garbage, broken streetlights, water leakage — report problems in your area with a photo "
                "and location. Upvote issues that affect you and track them till they are fixed.",
    },
    "hi": {
        "home": "🏠 होम", "report": "📢 शिकायत दर्ज करें", "map": "🗺️ नक्शा देखें", "issues": "📋 सभी शिकायतें",
        "track": "🔎 शिकायत ट्रैक करें", "analytics": "📊 विश्लेषण", "profile": "👤 मेरी प्रोफ़ाइल",
        "leaderboard": "🏆 लीडरबोर्ड", "admin": "🛠️ एडमिन पैनल", "about": "ℹ️ जानकारी",
        "login": "लॉगिन", "signup": "साइन अप", "logout": "लॉगआउट", "username": "यूज़रनेम",
        "password": "पासवर्ड", "full_name": "पूरा नाम", "welcome": "स्वागत है",
        "need_login": "इस सुविधा के लिए साइडबार से लॉगिन करें।",
        "hero": "गड्ढे, कचरा, खराब स्ट्रीटलाइट, पानी का रिसाव — फोटो और लोकेशन के साथ अपने इलाके की समस्या दर्ज करें। "
                "जो समस्याएँ आपको भी परेशान करती हैं उन्हें अपवोट करें और हल होने तक ट्रैक करें।",
    },
}

# ############################################################################
# 2. UTILS
# ############################################################################
DT_FMT = "%Y-%m-%d %H:%M:%S"
IST = timedelta(hours=5, minutes=30)  # server/browser may run in UTC, so always show Indian time


def now() -> datetime:
    return (datetime.now(timezone.utc) + IST).replace(tzinfo=None)


def now_str() -> str:
    return now().strftime(DT_FMT)


def parse_dt(s):
    if not isinstance(s, str) or not s:
        return None
    try:
        return datetime.strptime(s, DT_FMT)
    except ValueError:
        return None


# ----------------------------------------------------------------------------
# Security: password hashing with PBKDF2 + random salt (passwords never stored in plain text)
# ----------------------------------------------------------------------------
def hash_password(password: str, salt: str = None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), salt.encode(), 100_000).hex()
    return digest, salt


def verify_password(password: str, digest: str, salt: str) -> bool:
    return secrets.compare_digest(hash_password(password, salt)[0], digest)


# ----------------------------------------------------------------------------
# Geo
# ----------------------------------------------------------------------------
def haversine_m(lat1, lon1, lat2, lon2) -> float:
    """Distance in metres between two lat/lon points."""
    r = 6_371_000
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = math.radians(lat2 - lat1), math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def nearest_zone(lat, lon) -> str:
    return min(ZONES, key=lambda z: haversine_m(lat, lon, *ZONES[z]))


# ----------------------------------------------------------------------------
# Smart text analysis
# ----------------------------------------------------------------------------
def suggest_category(text: str):
    """Returns (category, confidence 0-1) based on keyword matches."""
    text = (text or "").lower()
    scores = {cat: sum(kw in text for kw in kws) for cat, kws in CATEGORY_KEYWORDS.items()}
    total = sum(scores.values())
    best = max(scores, key=scores.get)
    if scores[best] == 0:
        return "Other", 0.0
    return best, round(scores[best] / total, 2)


def detect_urgency(text: str):
    text = (text or "").lower()
    return [kw for kw in URGENT_KEYWORDS if kw in text]


def priority_score(severity, upvotes, created_at, text="") -> int:
    """Higher = fix first. Severity + public support + age + urgent words."""
    created = parse_dt(created_at) or now()
    age_days = max((now() - created).days, 0)
    score = SEVERITY_WEIGHT.get(severity, 2) * 10 + (upvotes or 0) * 3 + min(age_days, 30)
    if detect_urgency(text):
        score += 15
    return int(score)


def priority_label(score: int) -> str:
    if score >= 60:
        return "🔴 P1 - Urgent"
    if score >= 40:
        return "🟠 P2 - High"
    if score >= 25:
        return "🟡 P3 - Normal"
    return "🟢 P4 - Low"


def sla_info(category, status, created_at, resolved_at=None):
    """Returns (sla_days, days_taken_or_open, is_overdue)."""
    sla = CATEGORIES.get(category, CATEGORIES["Other"])["sla"]
    start = parse_dt(created_at) or now()
    end = parse_dt(resolved_at) or now()
    days = round((end - start).total_seconds() / 86400, 1)
    overdue = status not in ("Resolved", "Rejected") and days > sla
    return sla, days, overdue


def badge_for(points: int) -> str:
    badge = BADGES[0][1]
    for threshold, name in BADGES:
        if points >= threshold:
            badge = name
    return badge


def next_badge(points: int):
    for threshold, name in BADGES:
        if points < threshold:
            return name, threshold
    return None, None


# ----------------------------------------------------------------------------
# Images
# ----------------------------------------------------------------------------
def _to_float(x):
    try:
        return float(x)
    except TypeError:
        return x[0] / x[1]


def extract_gps(image_bytes: bytes):
    """Reads GPS location from photo EXIF (if the phone saved it). Returns (lat, lon) or None."""
    try:
        img = Image.open(io.BytesIO(image_bytes))
        gps = img.getexif().get_ifd(0x8825)
        if not gps or 2 not in gps or 4 not in gps:
            return None
        lat = sum(_to_float(v) / d for v, d in zip(gps[2], (1, 60, 3600)))
        lon = sum(_to_float(v) / d for v, d in zip(gps[4], (1, 60, 3600)))
        if gps.get(1) == "S":
            lat = -lat
        if gps.get(3) == "W":
            lon = -lon
        return round(lat, 6), round(lon, 6)
    except Exception:
        return None


def compress_image(image_bytes: bytes, max_side=1280, quality=72) -> bytes:
    """Resize + JPEG compress so the database stays small. Also fixes phone rotation."""
    img = Image.open(io.BytesIO(image_bytes))
    img = ImageOps.exif_transpose(img).convert("RGB")
    img.thumbnail((max_side, max_side))
    out = io.BytesIO()
    img.save(out, format="JPEG", quality=quality, optimize=True)
    return out.getvalue()

# ############################################################################
# 3. DATABASE
# ############################################################################
# On Streamlit Cloud / local: civiceye.db file. In the browser version (stlite / GitHub Pages) the
# database lives in /mnt, which is saved in the browser's IndexedDB so data survives a page refresh.
if os.environ.get("CIVICEYE_DB"):
    DB_PATH = os.environ["CIVICEYE_DB"]
elif sys.platform == "emscripten" and os.path.isdir("/mnt"):
    DB_PATH = "/mnt/civiceye.db"
else:
    DB_PATH = "civiceye.db"


# ----------------------------------------------------------------------------
# Low level helpers
# ----------------------------------------------------------------------------
def _connect():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    return conn


def _exec(sql, params=()):
    with closing(_connect()) as conn, conn:
        cur = conn.execute(sql, params)
        return cur.lastrowid


def _one(sql, params=()):
    with closing(_connect()) as conn:
        return conn.execute(sql, params).fetchone()


def _df(sql, params=()):
    with closing(_connect()) as conn:
        return pd.read_sql_query(sql, conn, params=params)


# ----------------------------------------------------------------------------
# Schema + seed
# ----------------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT UNIQUE NOT NULL,
    full_name TEXT,
    password_hash TEXT NOT NULL,
    salt TEXT NOT NULL,
    role TEXT DEFAULT 'citizen',          -- citizen | admin
    points INTEGER DEFAULT 0,
    created_at TEXT
);
CREATE TABLE IF NOT EXISTS issues (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    title TEXT NOT NULL,
    description TEXT,
    category TEXT,
    severity TEXT,
    department TEXT,
    zone TEXT,
    latitude REAL,
    longitude REAL,
    address TEXT,
    image BLOB,
    resolution_image BLOB,
    reporter_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    is_anonymous INTEGER DEFAULT 0,
    status TEXT DEFAULT 'Reported',
    upvotes INTEGER DEFAULT 0,
    admin_note TEXT,
    rating INTEGER,
    feedback TEXT,
    created_at TEXT,
    updated_at TEXT,
    resolved_at TEXT
);
CREATE TABLE IF NOT EXISTS upvotes (
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
    created_at TEXT,
    PRIMARY KEY (issue_id, user_id)
);
CREATE TABLE IF NOT EXISTS comments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    user_id INTEGER REFERENCES users(id) ON DELETE SET NULL,
    text TEXT,
    created_at TEXT
);
CREATE TABLE IF NOT EXISTS status_history (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    issue_id INTEGER REFERENCES issues(id) ON DELETE CASCADE,
    status TEXT,
    note TEXT,
    changed_by TEXT,
    changed_at TEXT
);
CREATE TABLE IF NOT EXISTS notifications (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER REFERENCES users(id) ON DELETE CASCADE,
    message TEXT,
    is_read INTEGER DEFAULT 0,
    created_at TEXT
);
"""


def init_db(admin_password: str):
    with closing(_connect()) as conn, conn:
        conn.executescript(SCHEMA)
    if not _one("SELECT id FROM users WHERE username='admin'"):
        create_user("admin", "Municipal Admin", admin_password, role="admin")
    if not _one("SELECT id FROM users WHERE username='demo'"):
        create_user("demo", "Demo Citizen", "demo123")
    if _one("SELECT COUNT(*) AS c FROM issues")["c"] == 0:
        _seed_demo_issues()


def _seed_demo_issues():
    """Realistic demo data spread over the last 45 days so maps and charts look good in the viva."""
    rnd = random.Random(42)
    demo_id = _one("SELECT id FROM users WHERE username='demo'")["id"]
    samples = [
        ("Big pothole near metro station", "Deep pothole, two-wheeler accident ho chuka hai.", "Pothole / Road Damage", "Critical", 28.6328, 77.2197, "Connaught Place"),
        ("Garbage not collected for a week", "Overflowing dustbin, bahut badbu aa rahi hai.", "Garbage / Sanitation", "Medium", 28.6519, 77.1909, "Karol Bagh"),
        ("Streetlights not working", "Poori gali mein andhera, women safety issue.", "Streetlight", "High", 28.5672, 77.2100, "Lajpat Nagar"),
        ("Water pipe leaking", "Clean water 3 din se road par waste ho raha hai.", "Water Leakage / Drainage", "High", 28.5494, 77.2001, "Hauz Khas"),
        ("Illegal parking blocking road", "Dono taraf cars, ambulance nahi nikal pati.", "Illegal Parking / Encroachment", "Medium", 28.6692, 77.2307, "Civil Lines"),
        ("Stray dogs near school", "Aggressive dogs near school gate, children are scared.", "Stray Animals", "High", 28.7041, 77.1025, "Pitampura"),
        ("Fallen tree on footpath", "Tree branch fell after storm, footpath blocked.", "Fallen Tree / Park Maintenance", "Medium", 28.6280, 77.2950, "Laxmi Nagar"),
        ("Open manhole on main road", "Open manhole, very dangerous at night.", "Pothole / Road Damage", "Critical", 28.6448, 77.2167, "Paharganj"),
        ("Drain overflowing", "Sewage overflow on road after rain.", "Water Leakage / Drainage", "High", 28.6100, 77.2300, "ITO"),
        ("Garbage dump near park", "Kachra dump park ke paas, mosquitoes.", "Garbage / Sanitation", "Medium", 28.5800, 77.0500, "Dwarka"),
        ("Broken road after pipeline work", "Road dug up and left broken.", "Pothole / Road Damage", "Medium", 28.6600, 77.1000, "Rajouri Garden"),
        ("Streetlight flickering", "Light flickers whole night.", "Streetlight", "Low", 28.5244, 77.1855, "Saket"),
        ("Hawkers encroaching footpath", "No space to walk on footpath.", "Illegal Parking / Encroachment", "Low", 28.6560, 77.2410, "Chandni Chowk"),
        ("Water logging in underpass", "Underpass full of water, vehicles stuck.", "Water Leakage / Drainage", "Critical", 28.5900, 77.1900, "Moti Bagh"),
        ("Park grass not cut", "Park is overgrown, snakes seen.", "Fallen Tree / Park Maintenance", "Low", 28.7200, 77.1200, "Rohini"),
        ("Cows sitting on highway", "Cattle on road causing traffic jams.", "Stray Animals", "Medium", 28.5355, 77.2700, "Okhla"),
        ("Garbage burning", "Log kachra jala rahe hain, smoke se breathing problem.", "Garbage / Sanitation", "High", 28.6300, 77.3100, "Mayur Vihar"),
        ("Pothole near hospital gate", "Ambulances slow down due to pothole near hospital.", "Pothole / Road Damage", "High", 28.5672, 77.2090, "AIIMS"),
    ]
    status_flow = ["Reported", "Acknowledged", "In Progress", "Resolved"]
    with closing(_connect()) as conn, conn:
        for title, desc, cat, sev, lat, lon, area in samples:
            created = now() - timedelta(days=rnd.randint(1, 45), hours=rnd.randint(0, 23))
            final = rnd.choices(["Reported", "Acknowledged", "In Progress", "Resolved", "Rejected"],
                                weights=[3, 2, 3, 5, 1])[0]
            resolved_at = None
            cur = conn.execute(
                """INSERT INTO issues (title, description, category, severity, department, zone, latitude, longitude,
                   address, reporter_id, status, upvotes, created_at, updated_at)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (title, desc, cat, sev, CATEGORIES[cat]["dept"], nearest_zone(lat, lon), lat, lon,
                 f"{area}, New Delhi", demo_id, final, rnd.randint(0, 25),
                 created.strftime(DT_FMT), created.strftime(DT_FMT)))
            iid = cur.lastrowid
            conn.execute("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
                         (iid, "Reported", "Issue reported by citizen", "demo", created.strftime(DT_FMT)))
            steps = ["Rejected"] if final == "Rejected" else status_flow[1:status_flow.index(final) + 1]
            t = created
            for step in steps:
                t = t + timedelta(hours=rnd.randint(6, 90))
                t = min(t, now())
                note = {"Acknowledged": "Complaint forwarded to department", "In Progress": "Team assigned, work started",
                        "Resolved": "Work completed", "Rejected": "Duplicate / not under municipal jurisdiction"}[step]
                conn.execute("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
                             (iid, step, note, "admin", t.strftime(DT_FMT)))
            if final == "Resolved":
                resolved_at = t.strftime(DT_FMT)
                conn.execute("UPDATE issues SET resolved_at=?, rating=?, admin_note=? WHERE id=?",
                             (resolved_at, rnd.randint(3, 5), "Work completed", iid))
            conn.execute("UPDATE issues SET updated_at=? WHERE id=?", (t.strftime(DT_FMT), iid))
        conn.execute("UPDATE users SET points=? WHERE id=?", (len(samples) * POINTS["report"], demo_id))


# ----------------------------------------------------------------------------
# Users
# ----------------------------------------------------------------------------
def create_user(username, full_name, password, role="citizen"):
    username = username.strip().lower()
    if _one("SELECT id FROM users WHERE username=?", (username,)):
        return None
    digest, salt = hash_password(password)
    return _exec("INSERT INTO users (username, full_name, password_hash, salt, role, created_at) VALUES (?,?,?,?,?,?)",
                 (username, full_name, digest, salt, role, now_str()))


def authenticate(username, password):
    row = _one("SELECT * FROM users WHERE username=?", (username.strip().lower(),))
    if row and verify_password(password, row["password_hash"], row["salt"]):
        return dict(row)
    return None


def get_user(user_id):
    row = _one("SELECT id, username, full_name, role, points, created_at FROM users WHERE id=?", (user_id,))
    return dict(row) if row else None


def add_points(user_id, pts):
    if user_id:
        _exec("UPDATE users SET points = points + ? WHERE id=?", (pts, user_id))


def users_df():
    return _df("""SELECT u.id, u.username, u.full_name, u.role, u.points, u.created_at,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id) AS reports
                  FROM users u ORDER BY u.id""")


def set_role(user_id, role):
    _exec("UPDATE users SET role=? WHERE id=?", (role, user_id))


def leaderboard_df(limit=10):
    return _df("""SELECT u.full_name AS name, u.username, u.points,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id) AS reports,
                  (SELECT COUNT(*) FROM issues i WHERE i.reporter_id=u.id AND i.status='Resolved') AS resolved
                  FROM users u WHERE u.role='citizen' ORDER BY u.points DESC LIMIT ?""", (limit,))


# ----------------------------------------------------------------------------
# Issues
# ----------------------------------------------------------------------------
def add_issue(d: dict):
    ts = now_str()
    iid = _exec("""INSERT INTO issues (title, description, category, severity, department, zone, latitude, longitude,
                   address, image, reporter_id, is_anonymous, status, created_at, updated_at)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?, 'Reported', ?, ?)""",
                (d["title"], d["description"], d["category"], d["severity"], CATEGORIES[d["category"]]["dept"],
                 nearest_zone(d["latitude"], d["longitude"]), d["latitude"], d["longitude"], d["address"],
                 d.get("image"), d["reporter_id"], int(d.get("is_anonymous", False)), ts, ts))
    _exec("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
          (iid, "Reported", "Issue reported by citizen", d.get("reporter_username", "citizen"), ts))
    add_points(d["reporter_id"], POINTS["report"])
    notify(d["reporter_id"], f"✅ Your issue #{iid} '{d['title']}' was registered. You earned {POINTS['report']} points!")
    return iid


ISSUE_COLS = """i.id, i.title, i.description, i.category, i.severity, i.department, i.zone, i.latitude, i.longitude,
    i.address, i.reporter_id, i.is_anonymous, i.status, i.upvotes, i.admin_note, i.rating, i.feedback,
    i.created_at, i.updated_at, i.resolved_at,
    (i.image IS NOT NULL) AS has_image, (i.resolution_image IS NOT NULL) AS has_resolution_image,
    CASE WHEN i.is_anonymous=1 THEN 'Anonymous' ELSE COALESCE(u.full_name, 'Unknown') END AS reporter_name,
    (SELECT COUNT(*) FROM comments c WHERE c.issue_id=i.id) AS comment_count"""


def issues_df():
    return _df(f"SELECT {ISSUE_COLS} FROM issues i LEFT JOIN users u ON u.id=i.reporter_id ORDER BY i.id DESC")


def get_issue(issue_id):
    row = _one(f"SELECT {ISSUE_COLS} FROM issues i LEFT JOIN users u ON u.id=i.reporter_id WHERE i.id=?", (issue_id,))
    return dict(row) if row else None


def get_image(issue_id, kind="image"):
    col = "resolution_image" if kind == "resolution" else "image"
    row = _one(f"SELECT {col} AS img FROM issues WHERE id=?", (issue_id,))
    return row["img"] if row else None


def recent_report_count(user_id, hours=1):
    since = (now() - timedelta(hours=hours)).strftime(DT_FMT)
    return _one("SELECT COUNT(*) AS c FROM issues WHERE reporter_id=? AND created_at>=?", (user_id, since))["c"]


def find_nearby(lat, lon, radius_m, category=None, open_only=True):
    df = issues_df()
    if df.empty:
        return df
    if category:
        df = df[df["category"] == category]
    if open_only:
        df = df[df["status"].isin(["Reported", "Acknowledged", "In Progress"])]
    if df.empty:
        return df
    df = df.copy()
    df["distance_m"] = df.apply(lambda r: haversine_m(lat, lon, r["latitude"], r["longitude"]), axis=1).round(0)
    return df[df["distance_m"] <= radius_m].sort_values("distance_m")


def update_issue(issue_id, status, note, admin_username, department=None, severity=None, resolution_image=None):
    issue = get_issue(issue_id)
    if not issue:
        return
    ts = now_str()
    resolved_at = ts if status == "Resolved" and issue["status"] != "Resolved" else issue["resolved_at"]
    if status != "Resolved":
        resolved_at = None
    _exec("""UPDATE issues SET status=?, admin_note=?, updated_at=?, resolved_at=?,
             department=COALESCE(?, department), severity=COALESCE(?, severity) WHERE id=?""",
          (status, note, ts, resolved_at, department, severity, issue_id))
    if resolution_image:
        _exec("UPDATE issues SET resolution_image=? WHERE id=?", (resolution_image, issue_id))
    if status != issue["status"] or note != issue["admin_note"]:
        _exec("INSERT INTO status_history (issue_id, status, note, changed_by, changed_at) VALUES (?,?,?,?,?)",
              (issue_id, status, note, admin_username, ts))
        notify(issue["reporter_id"], f"🔔 Issue #{issue_id} '{issue['title']}' is now **{status}**."
                                     + (f" Note: {note}" if note else ""))
        for row in _df("SELECT user_id FROM upvotes WHERE issue_id=?", (issue_id,)).itertuples():
            if row.user_id != issue["reporter_id"]:
                notify(row.user_id, f"🔔 An issue you supported (#{issue_id}) is now {status}.")
    if status == "Resolved" and issue["status"] != "Resolved":
        add_points(issue["reporter_id"], POINTS["issue_resolved"])


def bulk_update(issue_ids, status, note, admin_username):
    for iid in issue_ids:
        update_issue(int(iid), status, note, admin_username)


def delete_issue(issue_id):
    _exec("DELETE FROM issues WHERE id=?", (issue_id,))


def rate_issue(issue_id, rating, feedback):
    _exec("UPDATE issues SET rating=?, feedback=? WHERE id=?", (rating, feedback, issue_id))


def history_df(issue_id):
    return _df("SELECT status, note, changed_by, changed_at FROM status_history WHERE issue_id=? ORDER BY id",
               (issue_id,))


# ----------------------------------------------------------------------------
# Upvotes & comments
# ----------------------------------------------------------------------------
def upvote(issue_id, user_id):
    """Returns True if the upvote was added, False if the user had already upvoted."""
    if _one("SELECT 1 FROM upvotes WHERE issue_id=? AND user_id=?", (issue_id, user_id)):
        return False
    _exec("INSERT INTO upvotes (issue_id, user_id, created_at) VALUES (?,?,?)", (issue_id, user_id, now_str()))
    _exec("UPDATE issues SET upvotes = upvotes + 1 WHERE id=?", (issue_id,))
    add_points(user_id, POINTS["upvote_given"])
    return True


def user_upvotes(user_id):
    if not user_id:
        return set()
    return set(_df("SELECT issue_id FROM upvotes WHERE user_id=?", (user_id,))["issue_id"].tolist())


def add_comment(issue_id, user_id, text):
    _exec("INSERT INTO comments (issue_id, user_id, text, created_at) VALUES (?,?,?,?)",
          (issue_id, user_id, text, now_str()))
    add_points(user_id, POINTS["comment"])


def comments_df(issue_id):
    return _df("""SELECT c.text, c.created_at, COALESCE(u.full_name, 'Deleted user') AS name, u.role
                  FROM comments c LEFT JOIN users u ON u.id=c.user_id WHERE c.issue_id=? ORDER BY c.id""",
               (issue_id,))


# ----------------------------------------------------------------------------
# Notifications
# ----------------------------------------------------------------------------
def notify(user_id, message):
    if user_id:
        _exec("INSERT INTO notifications (user_id, message, created_at) VALUES (?,?,?)", (user_id, message, now_str()))


def notifications_df(user_id):
    return _df("SELECT id, message, is_read, created_at FROM notifications WHERE user_id=? ORDER BY id DESC LIMIT 50",
               (user_id,))


def unread_count(user_id):
    if not user_id:
        return 0
    return _one("SELECT COUNT(*) AS c FROM notifications WHERE user_id=? AND is_read=0", (user_id,))["c"]


def mark_all_read(user_id):
    _exec("UPDATE notifications SET is_read=1 WHERE user_id=?", (user_id,))


def default_location():
    return DEFAULT_LOCATION

# ############################################################################
# 4. UI (STREAMLIT PAGES)
# ############################################################################

st.set_page_config(page_title=f"{APP_NAME} - Civic Issue Reporting", page_icon="🏙️", layout="wide")


# ----------------------------------------------------------------------------
# SETUP
# ----------------------------------------------------------------------------
def get_secret(key, default):
    try:
        return st.secrets[key]
    except Exception:
        return default


@st.cache_resource
def setup_database():
    init_db(get_secret("ADMIN_PASSWORD", "admin123"))
    return True


setup_database()

for k, v in {"user": None, "lang": "en", "report_nonce": 0, "flash": None, "page_no": 1}.items():
    st.session_state.setdefault(k, v)


def t(key):
    return T[st.session_state.lang].get(key, T["en"].get(key, key))


def current_user():
    u = st.session_state.user
    if u:  # refresh points / role from DB
        u = get_user(u["id"])
        st.session_state.user = u
    return u


st.markdown("""
<style>
.block-container {padding-top: 2rem;}
.pill {padding: 2px 10px; border-radius: 12px; font-size: 0.78rem; font-weight: 600; display: inline-block;}
.hero {padding: 1.6rem 1.8rem; border-radius: 16px; color: white; margin-bottom: 1rem;
       background: linear-gradient(120deg, #1565C0 0%, #00897B 100%);}
.hero h1 {color: white; margin: 0 0 .3rem 0;}
.hero p {font-size: 1.05rem; margin: 0; opacity: .95;}
.small-muted {opacity: .7; font-size: .85rem;}
div[data-testid="stMetric"] {background: rgba(128,128,128,.08); border-radius: 12px; padding: 10px 14px;}
</style>
""", unsafe_allow_html=True)


def pill(text, color, text_color="white"):
    return f'<span class="pill" style="background:{color};color:{text_color}">{text}</span>'


def status_pill(status):
    return pill(status, STATUS_COLORS.get(status, "#555"), "black" if status == "In Progress" else "white")


def enrich(df: pd.DataFrame) -> pd.DataFrame:
    """Adds priority score, SLA and overdue columns."""
    if df.empty:
        for c in ["priority", "priority_label", "sla_days", "days_open", "overdue"]:
            df[c] = []
        return df
    df = df.copy()
    df["priority"] = df.apply(lambda r: priority_score(r["severity"], r["upvotes"], r["created_at"],
                                                       f"{r['title']} {r['description']}"), axis=1)
    df["priority_label"] = df["priority"].apply(priority_label)
    sla = df.apply(lambda r: sla_info(r["category"], r["status"], r["created_at"], r["resolved_at"]), axis=1)
    df["sla_days"] = [s[0] for s in sla]
    df["days_open"] = [s[1] for s in sla]
    df["overdue"] = [s[2] for s in sla]
    return df


def require_login():
    if not current_user():
        st.warning("🔒 " + t("need_login"))
        st.info("Demo account: **demo / demo123**")
        st.stop()


# ----------------------------------------------------------------------------
# SIDEBAR: language, auth, navigation
# ----------------------------------------------------------------------------
with st.sidebar:
    st.markdown(f"## 🏙️ {APP_NAME}")
    st.caption(TAGLINE)
    lang = st.radio("Language / भाषा", ["English", "हिंदी"], horizontal=True,
                    index=0 if st.session_state.lang == "en" else 1)
    st.session_state.lang = "en" if lang == "English" else "hi"

    user = current_user()
    if user:
        st.success(f"{t('welcome')}, **{user['full_name']}**")
        st.markdown(f"{badge_for(user['points'])} · ⭐ **{user['points']}** pts"
                    + (" · 🛡️ Admin" if user["role"] == "admin" else ""))
        unread = unread_count(user["id"])
        if unread:
            st.markdown(f"🔔 **{unread}** new notification(s) → see *My Profile*")
        if st.button(t("logout")):
            st.session_state.user = None
            st.rerun()
    else:
        tab_login, tab_signup = st.tabs([t("login"), t("signup")])
        with tab_login:
            with st.form("login_form"):
                un = st.text_input(t("username"))
                pw = st.text_input(t("password"), type="password")
                if st.form_submit_button(t("login")):
                    u = authenticate(un, pw)
                    if u:
                        st.session_state.user = get_user(u["id"])
                        st.rerun()
                    else:
                        st.error("Invalid username or password")
            st.caption("Demo: demo / demo123 · admin / admin123")
        with tab_signup:
            with st.form("signup_form", clear_on_submit=True):
                fn = st.text_input(t("full_name"))
                un2 = st.text_input(t("username") + " (3-20 letters/numbers)")
                pw2 = st.text_input(t("password") + " (min 6)", type="password")
                pw3 = st.text_input("Confirm password", type="password")
                if st.form_submit_button(t("signup")):
                    if not fn.strip() or not re.fullmatch(r"[A-Za-z0-9_]{3,20}", un2 or ""):
                        st.error("Enter your name and a valid username.")
                    elif len(pw2) < 6 or pw2 != pw3:
                        st.error("Password must be 6+ characters and both must match.")
                    elif create_user(un2, fn.strip(), pw2) is None:
                        st.error("Username already taken.")
                    else:
                        st.session_state.user = get_user(authenticate(un2, pw2)["id"])
                        st.rerun()

    st.markdown("---")
    pages = ["home", "report", "map", "issues", "track", "analytics", "leaderboard", "profile"]
    if user and user["role"] == "admin":
        pages.append("admin")
    pages.append("about")
    page = st.radio("Navigate", pages, format_func=t, label_visibility="collapsed")

    st.markdown("---")
    st.markdown("**Status legend**")
    st.markdown(" ".join(status_pill(s) for s in STATUSES), unsafe_allow_html=True)

if st.session_state.flash:
    st.success(st.session_state.flash)
    st.session_state.flash = None


# ----------------------------------------------------------------------------
# REUSABLE ISSUE CARD
# ----------------------------------------------------------------------------
def issue_card(r, upvoted: set, key: str, compact=False):
    user = st.session_state.user
    iid = int(r["id"])
    icon = CATEGORIES.get(r["category"], {}).get("icon", "📌")
    with st.container(border=True):
        left, right = st.columns([3, 1])
        with left:
            st.markdown(f"#### {icon} #{iid} · {r['title']}")
            tags = [status_pill(r["status"]), pill(r["severity"], "#5E35B1"), pill(r["priority_label"], "#37474F")]
            if r["overdue"]:
                tags.append(pill(f"⏰ Overdue ({r['days_open']}d / SLA {r['sla_days']}d)", "#B71C1C"))
            st.markdown(" ".join(tags), unsafe_allow_html=True)
            if not compact:
                st.write(r["description"])
            st.markdown(f'<span class="small-muted">📍 {r["address"]} · 🏛️ {r["department"]} · 🗺️ {r["zone"]} · '
                        f'👤 {r["reporter_name"]} · 🕒 {r["created_at"][:16]} · 💬 {r["comment_count"]}</span>',
                        unsafe_allow_html=True)
            if r["admin_note"]:
                st.info(f"🏛️ Authority update: {r['admin_note']}")
        with right:
            if r["has_image"]:
                st.image(get_image(iid), caption="Reported photo")
            if user:
                done = iid in upvoted
                own = r["reporter_id"] == user["id"]
                label = f"👍 {r['upvotes']}" + (" ✓" if done else "")
                if st.button(label, key=f"up_{key}_{iid}", disabled=done or own,
                             help="Your own issue" if own else "Upvote = this affects me too"):
                    upvote(iid, user["id"])
                    st.toast("Thanks! Upvote added 👍")
                    st.rerun()
            else:
                st.markdown(f"👍 **{r['upvotes']}** upvotes")

        if compact:
            return
        with st.expander("📜 Timeline, photos & comments"):
            tab1, tab2, tab3 = st.tabs(["Timeline", "Before / After", "Comments"])
            with tab1:
                stage = {"Reported": 0.25, "Acknowledged": 0.5, "In Progress": 0.75, "Resolved": 1.0, "Rejected": 1.0}
                st.progress(stage.get(r["status"], 0.25), text=f"Current status: {r['status']}")
                for h in history_df(iid).itertuples():
                    st.markdown(f"- **{h.status}** · {h.changed_at[:16]} · by *{h.changed_by}*"
                                + (f" — {h.note}" if h.note else ""))
            with tab2:
                c1, c2 = st.columns(2)
                with c1:
                    st.markdown("**Before**")
                    if r["has_image"]:
                        st.image(get_image(iid))
                    else:
                        st.caption("No photo")
                with c2:
                    st.markdown("**After (resolution proof)**")
                    if r["has_resolution_image"]:
                        st.image(get_image(iid, "resolution"))
                    else:
                        st.caption("Not uploaded yet")
            with tab3:
                for c in comments_df(iid).itertuples():
                    who = f"🛡️ {c.name}" if c.role == "admin" else f"👤 {c.name}"
                    st.markdown(f"**{who}** · <span class='small-muted'>{c.created_at[:16]}</span><br>{c.text}",
                                unsafe_allow_html=True)
                if user:
                    with st.form(f"cm_{key}_{iid}", clear_on_submit=True):
                        txt = st.text_input("Add a comment", max_chars=300)
                        if st.form_submit_button("Post") and txt.strip():
                            add_comment(iid, user["id"], txt.strip())
                            st.rerun()

        # Citizen feedback after resolution
        if user and r["reporter_id"] == user["id"] and r["status"] == "Resolved" and pd.isna(r["rating"]):
            with st.form(f"rate_{key}_{iid}"):
                st.markdown("**⭐ Your issue was resolved! How satisfied are you?**")
                rating = st.slider("Rating", 1, 5, 4)
                fb = st.text_input("Feedback (optional)")
                if st.form_submit_button("Submit feedback"):
                    rate_issue(iid, rating, fb)
                    st.rerun()


def deck_map(df, mode="scatter", height=480):
    """Interactive PyDeck map: coloured dots or heatmap."""
    if df.empty:
        st.info("Nothing to show on the map.")
        return
    d = df[["id", "title", "category", "status", "upvotes", "address", "latitude", "longitude", "priority"]].copy()
    d["color"] = d["status"].map(lambda s: STATUS_RGB.get(s, [80, 80, 80]) + [200])
    d["radius"] = 60 + d["upvotes"] * 12
    view = pdk.ViewState(latitude=float(d["latitude"].mean()), longitude=float(d["longitude"].mean()), zoom=10.3)
    if mode == "heat":
        layers = [pdk.Layer("HeatmapLayer", data=d, get_position="[longitude, latitude]",
                            get_weight="priority", radius_pixels=60, opacity=0.8)]
        tooltip = None
    else:
        layers = [pdk.Layer("ScatterplotLayer", data=d, get_position="[longitude, latitude]",
                            get_fill_color="color", get_radius="radius", radius_min_pixels=5,
                            radius_max_pixels=30, pickable=True, stroked=True, get_line_color=[255, 255, 255],
                            line_width_min_pixels=1)]
        tooltip = {"html": "<b>#{id} {title}</b><br/>{category}<br/>Status: {status}<br/>👍 {upvotes}<br/>{address}"}
    st.pydeck_chart(pdk.Deck(layers=layers, initial_view_state=view, tooltip=tooltip, map_style=None), height=height)


# ----------------------------------------------------------------------------
# PAGE: HOME
# ----------------------------------------------------------------------------
def page_home():
    st.markdown(f'<div class="hero"><h1>🏙️ {APP_NAME}</h1><p>{t("hero")}</p></div>', unsafe_allow_html=True)
    df = enrich(issues_df())
    total = len(df)
    resolved = df[df["status"] == "Resolved"]
    open_ = df[df["status"].isin(OPEN_STATUSES)]
    avg_days = resolved["days_open"].mean() if len(resolved) else 0
    week_ago = (now() - timedelta(days=7)).strftime("%Y-%m-%d")

    c = st.columns(6)
    c[0].metric("Total Issues", total, f"+{(df['created_at'] >= week_ago).sum()} this week")
    c[1].metric("Open", len(open_))
    c[2].metric("Resolved", len(resolved))
    c[3].metric("Resolution Rate", f"{len(resolved) / total * 100:.0f}%" if total else "0%")
    c[4].metric("Avg Fix Time", f"{avg_days:.1f} days")
    c[5].metric("Overdue (SLA)", int(open_["overdue"].sum()))

    left, right = st.columns([3, 2])
    with left:
        st.subheader("🗺️ Live issues")
        deck_map(open_ if len(open_) else df, height=380)
    with right:
        st.subheader("🔥 Most urgent open issues")
        upvoted = user_upvotes(st.session_state.user["id"]) if st.session_state.user else set()
        for _, r in open_.sort_values("priority", ascending=False).head(4).iterrows():
            issue_card(r, upvoted, "home", compact=True)

    st.subheader("How it works")
    s = st.columns(4)
    s[0].markdown("**1. 📸 Report**\n\nPhoto + location upload karo. Category apne aap suggest hogi.")
    s[1].markdown("**2. 👍 Support**\n\nDusre citizens upvote karte hain, priority badhti hai.")
    s[2].markdown("**3. 🏛️ Action**\n\nIssue sahi department ko auto-assign hota hai, SLA ke saath.")
    s[3].markdown("**4. ✅ Resolved**\n\nBefore/after photo, notification aur aapka feedback.")


# ----------------------------------------------------------------------------
# PAGE: REPORT
# ----------------------------------------------------------------------------
def page_report():
    st.title(t("report"))
    require_login()
    user = current_user()

    recent = recent_report_count(user["id"])
    if recent >= MAX_REPORTS_PER_HOUR and user["role"] != "admin":
        st.error(f"🚫 Spam protection: you can submit max {MAX_REPORTS_PER_HOUR} reports per hour. Try later.")
        return

    n = st.session_state.report_nonce
    lat_key, lon_key = f"lat_{n}", f"lon_{n}"
    st.session_state.setdefault(lat_key, default_location()[0])
    st.session_state.setdefault(lon_key, default_location()[1])

    st.markdown("#### 1️⃣ Photo")
    photo = st.file_uploader("Upload a photo of the problem (GPS location is read from the photo automatically)",
                             type=["jpg", "jpeg", "png", "webp"], key=f"photo_{n}")
    img_bytes = None
    if photo is not None:
        if photo.size > MAX_IMAGE_MB * 1024 * 1024:
            st.error(f"Photo must be under {MAX_IMAGE_MB} MB.")
        else:
            raw = photo.getvalue()
            try:
                img_bytes = compress_image(raw)
            except Exception:
                st.error("Could not read this image. Please upload a JPG/PNG.")
            gps = extract_gps(raw)
            if gps and st.session_state.get(f"gps_applied_{n}") != photo.file_id:
                st.session_state[lat_key], st.session_state[lon_key] = gps
                st.session_state[f"gps_applied_{n}"] = photo.file_id
                st.toast(f"📍 Location detected from photo: {gps[0]}, {gps[1]}")
            if img_bytes:
                st.image(img_bytes, width=320,
                         caption=f"Compressed {len(raw) // 1024} KB → {len(img_bytes) // 1024} KB")

    st.markdown("#### 2️⃣ Describe the problem")
    title = st.text_input("Issue title *", key=f"title_{n}", max_chars=100,
                          placeholder="e.g. Big pothole near bus stop")
    desc = st.text_area("Description *", key=f"desc_{n}", max_chars=1000,
                        placeholder="Kya problem hai, kab se hai, kisko dikkat ho rahi hai...")

    text = f"{title} {desc}"
    suggested, conf = suggest_category(text)
    urgent = detect_urgency(text)
    if title or desc:
        st.caption(f"🤖 AI suggestion → category: **{suggested}** (confidence {conf:.0%})")
    if urgent:
        st.warning(f"⚠️ Urgency words detected: *{', '.join(urgent)}* — severity set to High. Change if needed.")

    c1, c2 = st.columns(2)
    cats = list(CATEGORIES)
    category = c1.selectbox("Category", cats, index=cats.index(suggested))
    severity = c2.select_slider("Severity", SEVERITIES, value="High" if urgent else "Medium")
    info = CATEGORIES[category]
    st.caption(f"🏛️ Will be assigned to **{info['dept']}** · Target resolution (SLA): **{info['sla']} days**")

    st.markdown("#### 3️⃣ Location")
    map_ok, need_rerun = False, False
    if HAS_FOLIUM:
        try:
            st.caption("🖱️ Map par click karke exact location choose karo.")
            m = folium.Map(location=[st.session_state[lat_key], st.session_state[lon_key]], zoom_start=14)
            folium.Marker([st.session_state[lat_key], st.session_state[lon_key]], tooltip="Issue location",
                          icon=folium.Icon(color="red", icon="exclamation-sign")).add_to(m)
            out = st_folium(m, height=360, key=f"pick_{n}", returned_objects=["last_clicked"])
            map_ok = True
            click = (out or {}).get("last_clicked")
            if click:
                pt = (round(click["lat"], 6), round(click["lng"], 6))
                if st.session_state.get(f"click_applied_{n}") != pt:
                    st.session_state[f"click_applied_{n}"] = pt
                    st.session_state[lat_key], st.session_state[lon_key] = pt
                    need_rerun = True
        except Exception:
            map_ok = False  # map picker failed: fall back to manual latitude/longitude
    if need_rerun:
        st.rerun()
    if not map_ok:
        st.caption("💡 Google Maps par location long-press karke latitude, longitude copy karo.")

    c1, c2 = st.columns(2)
    lat = c1.number_input("Latitude", key=lat_key, format="%.6f", min_value=-90.0, max_value=90.0)
    lon = c2.number_input("Longitude", key=lon_key, format="%.6f", min_value=-180.0, max_value=180.0)
    address = st.text_input("Address / Landmark *", key=f"addr_{n}", placeholder="e.g. Sector 15, near City Mall")
    st.caption(f"🗺️ Auto-detected zone: **{nearest_zone(lat, lon)}**")
    if not map_ok:
        st.map(pd.DataFrame({"lat": [lat], "lon": [lon]}), zoom=13, height=250)

    # Duplicate detection
    dups = find_nearby(lat, lon, DUPLICATE_RADIUS_M, category)
    if not dups.empty:
        st.warning(f"🔁 {len(dups)} similar open issue(s) already reported within {DUPLICATE_RADIUS_M} m. "
                   "If it's the same problem, please upvote it instead of creating a duplicate.")
        upvoted = user_upvotes(user["id"])
        for _, d in dups.head(3).iterrows():
            cc1, cc2 = st.columns([4, 1])
            cc1.markdown(f"**#{d['id']} {d['title']}** · {d['distance_m']:.0f} m away · 👍 {d['upvotes']}")
            if cc2.button("👍 Same issue", key=f"dup_{n}_{d['id']}",
                          disabled=int(d["id"]) in upvoted or d["reporter_id"] == user["id"]):
                upvote(int(d["id"]), user["id"])
                st.session_state.flash = f"Upvoted issue #{d['id']}. Thanks for avoiding a duplicate!"
                st.session_state.report_nonce += 1
                st.rerun()

    st.markdown("#### 4️⃣ Submit")
    anon = st.checkbox("Report anonymously (your name will be hidden publicly)", key=f"anon_{n}")
    if st.button("🚀 Submit Report", type="primary"):
        errors = []
        if len(title.strip()) < 5:
            errors.append("Title should be at least 5 characters.")
        if len(desc.strip()) < 10:
            errors.append("Description should be at least 10 characters.")
        if not address.strip():
            errors.append("Address / landmark is required.")
        if errors:
            for e in errors:
                st.error(e)
        else:
            iid = add_issue({
                "title": title.strip(), "description": desc.strip(), "category": category, "severity": severity,
                "latitude": lat, "longitude": lon, "address": address.strip(), "image": img_bytes,
                "reporter_id": user["id"], "reporter_username": user["username"], "is_anonymous": anon,
            })
            st.session_state.flash = (f"✅ Issue reported! Tracking ID **#{iid}** · assigned to {info['dept']} · "
                                      f"+{POINTS['report']} points")
            st.session_state.report_nonce += 1
            st.balloons()
            st.rerun()


# ----------------------------------------------------------------------------
# PAGE: MAP
# ----------------------------------------------------------------------------
def page_map():
    st.title(t("map"))
    df = enrich(issues_df())
    c1, c2, c3 = st.columns(3)
    cats = c1.multiselect("Category", list(CATEGORIES), default=list(CATEGORIES))
    stats = c2.multiselect("Status", STATUSES, default=STATUSES)
    days = c3.slider("Reported in last N days", 1, 365, 90)
    since = (now() - timedelta(days=days)).strftime("%Y-%m-%d")
    f = df[df["category"].isin(cats) & df["status"].isin(stats) & (df["created_at"] >= since)]
    st.caption(f"Showing {len(f)} of {len(df)} issues")

    tab1, tab2, tab3, tab4 = st.tabs(["📍 Markers", "🔥 Heatmap (hotspots)", "📡 Near me", "🗺️ Zones"])
    with tab1:
        deck_map(f)
        st.caption("Hover over a dot for details. Dot colour = status, size = upvotes.")
    with tab2:
        deck_map(f, mode="heat")
        st.caption("Heatmap weighted by priority score — shows the city's problem hotspots for planning.")
    with tab3:
        cc1, cc2, cc3 = st.columns(3)
        my_lat = cc1.number_input("Your latitude", value=default_location()[0], format="%.6f")
        my_lon = cc2.number_input("Your longitude", value=default_location()[1], format="%.6f")
        radius = cc3.slider("Radius (km)", 0.5, 20.0, 3.0, 0.5)
        near = find_nearby(my_lat, my_lon, radius * 1000, open_only=False)
        st.write(f"**{len(near)}** issue(s) within {radius} km")
        if not near.empty:
            near = enrich(near)
            deck_map(near, height=380)
            st.dataframe(near[["id", "title", "category", "status", "distance_m", "upvotes"]], hide_index=True)
    with tab4:
        if f.empty:
            st.info("No data.")
        else:
            z = f.groupby("zone").agg(total=("id", "count"),
                                      open=("status", lambda s: s.isin(OPEN_STATUSES).sum()),
                                      resolved=("status", lambda s: (s == "Resolved").sum()),
                                      overdue=("overdue", "sum")).reset_index()
            z["resolution_rate_%"] = (z["resolved"] / z["total"] * 100).round(0)
            st.dataframe(z.sort_values("open", ascending=False), hide_index=True)
            st.bar_chart(z.set_index("zone")[["open", "resolved"]])


# ----------------------------------------------------------------------------
# PAGE: ALL ISSUES
# ----------------------------------------------------------------------------
def page_issues():
    st.title(t("issues"))
    df = enrich(issues_df())
    user = st.session_state.user
    upvoted = user_upvotes(user["id"]) if user else set()

    c1, c2, c3, c4 = st.columns([2, 1, 1, 1])
    q = c1.text_input("🔍 Search", placeholder="Title, description, area, ID...")
    cat = c2.selectbox("Category", ["All"] + list(CATEGORIES))
    status = c3.selectbox("Status", ["All", "Open only"] + STATUSES)
    sort = c4.selectbox("Sort by", ["Priority", "Newest", "Most upvoted", "Most discussed", "Oldest open"])
    c5, c6, c7 = st.columns(3)
    zone = c5.selectbox("Zone", ["All"] + list(ZONES))
    sev = c6.selectbox("Severity", ["All"] + SEVERITIES)
    overdue_only = c7.toggle("⏰ Only overdue (SLA breached)")

    if q:
        ql = q.lower().lstrip("#")
        df = df[df["title"].str.lower().str.contains(ql, regex=False) |
                df["description"].str.lower().str.contains(ql, regex=False) |
                df["address"].str.lower().str.contains(ql, regex=False) |
                (df["id"].astype(str) == ql)]
    if cat != "All":
        df = df[df["category"] == cat]
    if status == "Open only":
        df = df[df["status"].isin(OPEN_STATUSES)]
    elif status != "All":
        df = df[df["status"] == status]
    if zone != "All":
        df = df[df["zone"] == zone]
    if sev != "All":
        df = df[df["severity"] == sev]
    if overdue_only:
        df = df[df["overdue"]]

    df = {"Priority": lambda d: d.sort_values("priority", ascending=False),
          "Newest": lambda d: d.sort_values("created_at", ascending=False),
          "Most upvoted": lambda d: d.sort_values("upvotes", ascending=False),
          "Most discussed": lambda d: d.sort_values("comment_count", ascending=False),
          "Oldest open": lambda d: d[d["status"].isin(OPEN_STATUSES)].sort_values("created_at")}[sort](df)

    per_page = 8
    pages = max(1, -(-len(df) // per_page))
    cc1, cc2 = st.columns([3, 1])
    cc1.caption(f"{len(df)} issue(s) found")
    page_no = cc2.number_input("Page", 1, pages, 1, label_visibility="collapsed")
    for _, r in df.iloc[(page_no - 1) * per_page: page_no * per_page].iterrows():
        issue_card(r, upvoted, "list")
    st.caption(f"Page {page_no} of {pages}")

    st.download_button("⬇️ Download filtered list (CSV)",
                       df.drop(columns=["has_image", "has_resolution_image", "reporter_id"]).to_csv(index=False),
                       "civiceye_issues.csv", "text/csv")


# ----------------------------------------------------------------------------
# PAGE: TRACK
# ----------------------------------------------------------------------------
def page_track():
    st.title(t("track"))
    iid = st.number_input("Enter your tracking ID", min_value=1, step=1)
    issue = get_issue(int(iid))
    if not issue:
        st.info("No issue found with this ID.")
        return
    r = enrich(pd.DataFrame([issue])).iloc[0]
    sla, days, overdue = r["sla_days"], r["days_open"], r["overdue"]
    c = st.columns(4)
    c[0].metric("Status", r["status"])
    c[1].metric("Days " + ("taken" if r["status"] == "Resolved" else "open"), days)
    c[2].metric("SLA target", f"{sla} days", "Overdue" if overdue else "On track",
                delta_color="inverse" if overdue else "normal")
    c[3].metric("Priority", r["priority_label"])
    upvoted = user_upvotes(st.session_state.user["id"]) if st.session_state.user else set()
    issue_card(r, upvoted, "track")


# ----------------------------------------------------------------------------
# PAGE: ANALYTICS
# ----------------------------------------------------------------------------
def page_analytics():
    st.title(t("analytics"))
    df = enrich(issues_df())
    if df.empty:
        st.info("No data yet.")
        return
    df["created_date"] = pd.to_datetime(df["created_at"]).dt.date
    resolved = df[df["status"] == "Resolved"].copy()
    resolved["resolved_date"] = pd.to_datetime(resolved["resolved_at"]).dt.date

    sla_ok = (resolved["days_open"] <= resolved["sla_days"]).mean() * 100 if len(resolved) else 0
    rated = df["rating"].dropna()
    c = st.columns(5)
    c[0].metric("Total reports", len(df))
    c[1].metric("Resolved", len(resolved))
    c[2].metric("Avg resolution", f"{resolved['days_open'].mean():.1f} d" if len(resolved) else "-")
    c[3].metric("SLA compliance", f"{sla_ok:.0f}%")
    c[4].metric("Citizen satisfaction", f"{rated.mean():.1f} ⭐" if len(rated) else "-")

    tabs = st.tabs(["📈 Trends", "🏷️ Categories", "🏛️ Departments", "🗺️ Zones", "😊 Satisfaction"])
    with tabs[0]:
        rng = pd.date_range(end=now().date(), periods=45).date
        rep = df.groupby("created_date").size().reindex(rng, fill_value=0)
        res = resolved.groupby("resolved_date").size().reindex(rng, fill_value=0)
        trend = pd.DataFrame({"Reported": rep.values, "Resolved": res.values}, index=pd.to_datetime(rng))
        st.markdown("**Daily reported vs resolved (last 45 days)**")
        st.line_chart(trend)
        st.markdown("**Cumulative backlog (open issues over time)**")
        st.area_chart((trend["Reported"] - trend["Resolved"]).cumsum().rename("Backlog"))
    with tabs[1]:
        g = df.groupby("category").agg(total=("id", "count"), upvotes=("upvotes", "sum"),
                                       open=("status", lambda s: s.isin(OPEN_STATUSES).sum())).reset_index()
        avg = resolved.groupby("category")["days_open"].mean().round(1).rename("avg_fix_days")
        g = g.merge(avg, on="category", how="left")
        g["sla_days"] = g["category"].map(lambda x: CATEGORIES[x]["sla"])
        st.bar_chart(g.set_index("category")[["total", "open"]])
        st.dataframe(g.sort_values("total", ascending=False), hide_index=True)
        st.markdown("**Severity mix by category**")
        st.bar_chart(pd.crosstab(df["category"], df["severity"])[[s for s in SEVERITIES if s in df["severity"].values]])
    with tabs[2]:
        d = df.groupby("department").agg(total=("id", "count"),
                                         resolved=("status", lambda s: (s == "Resolved").sum()),
                                         overdue=("overdue", "sum"), avg_rating=("rating", "mean")).reset_index()
        d = d.merge(resolved.groupby("department")["days_open"].mean().round(1).rename("avg_fix_days"),
                    on="department", how="left")
        d["resolution_rate_%"] = (d["resolved"] / d["total"] * 100).round(0)
        d["avg_rating"] = d["avg_rating"].round(1)
        st.markdown("**Department performance scorecard**")
        st.dataframe(d.sort_values("resolution_rate_%", ascending=False), hide_index=True)
        st.bar_chart(d.set_index("department")["resolution_rate_%"])
    with tabs[3]:
        z = df.groupby(["zone", "status"]).size().unstack(fill_value=0)
        st.bar_chart(z)
        st.dataframe(z)
    with tabs[4]:
        if len(rated):
            st.bar_chart(rated.astype(int).value_counts().sort_index().rename("count"))
            fb = df.dropna(subset=["feedback"])
            fb = fb[fb["feedback"].str.strip() != ""]
            for r in fb.itertuples():
                st.markdown(f"- {'⭐' * int(r.rating)} **#{r.id}** — {r.feedback}")
        else:
            st.info("No ratings yet.")


# ----------------------------------------------------------------------------
# PAGE: LEADERBOARD
# ----------------------------------------------------------------------------
def page_leaderboard():
    st.title(t("leaderboard"))
    st.caption(f"Points: report +{POINTS['report']} · your issue resolved +{POINTS['issue_resolved']} · "
               f"comment +{POINTS['comment']} · upvote +{POINTS['upvote_given']}")
    lb = leaderboard_df(20)
    if lb.empty:
        st.info("No citizens yet.")
        return
    medals = ["🥇", "🥈", "🥉"]
    lb.insert(0, "rank", [medals[i] if i < 3 else str(i + 1) for i in range(len(lb))])
    lb["badge"] = lb["points"].apply(badge_for)
    st.dataframe(lb, hide_index=True)


# ----------------------------------------------------------------------------
# PAGE: PROFILE
# ----------------------------------------------------------------------------
def page_profile():
    st.title(t("profile"))
    require_login()
    user = current_user()
    c = st.columns(3)
    c[0].metric("Points", user["points"])
    c[1].metric("Badge", badge_for(user["points"]))
    mine = enrich(issues_df())
    mine = mine[mine["reporter_id"] == user["id"]]
    c[2].metric("My reports", len(mine), f"{(mine['status'] == 'Resolved').sum()} resolved")
    nb, need = next_badge(user["points"])
    if nb:
        st.progress(min(user["points"] / need, 1.0), text=f"{need - user['points']} points to unlock {nb}")

    tab1, tab2 = st.tabs([f"🔔 Notifications ({unread_count(user['id'])} new)", "📋 My issues"])
    with tab1:
        notes = notifications_df(user["id"])
        if notes.empty:
            st.info("No notifications yet.")
        else:
            if st.button("Mark all as read"):
                mark_all_read(user["id"])
                st.rerun()
            for nrow in notes.itertuples():
                st.markdown(("🆕 " if not nrow.is_read else "") + f"{nrow.message} "
                            f"<span class='small-muted'>· {nrow.created_at[:16]}</span>", unsafe_allow_html=True)
    with tab2:
        if mine.empty:
            st.info("You haven't reported anything yet.")
        for _, r in mine.iterrows():
            issue_card(r, user_upvotes(user["id"]), "mine")


# ----------------------------------------------------------------------------
# PAGE: ADMIN
# ----------------------------------------------------------------------------
def page_admin():
    user = current_user()
    if not user or user["role"] != "admin":
        st.error("Admins only.")
        return
    st.title(t("admin"))
    df = enrich(issues_df())
    tabs = st.tabs(["🚨 Priority queue", "✏️ Manage issue", "📦 Bulk actions", "👥 Users", "⬇️ Export"])

    with tabs[0]:
        q = df[df["status"].isin(OPEN_STATUSES)].sort_values(["overdue", "priority"], ascending=False)
        c = st.columns(3)
        c[0].metric("Open issues", len(q))
        c[1].metric("Overdue", int(q["overdue"].sum()))
        c[2].metric("Critical", int((q["severity"] == "Critical").sum()))
        st.dataframe(q[["id", "title", "category", "department", "zone", "severity", "upvotes", "priority",
                        "priority_label", "days_open", "sla_days", "overdue", "status"]], hide_index=True)

    with tabs[1]:
        if df.empty:
            st.info("No issues.")
        else:
            opts = {f"#{r.id} · {r.title} ({r.status})": int(r.id) for r in df.itertuples()}
            iid = opts[st.selectbox("Select issue", list(opts))]
            r = df[df["id"] == iid].iloc[0]
            issue_card(r, set(), "admin", compact=True)
            with st.form("admin_update"):
                c1, c2, c3 = st.columns(3)
                new_status = c1.selectbox("Status", STATUSES, index=STATUSES.index(r["status"]))
                depts = sorted({v["dept"] for v in CATEGORIES.values()})
                new_dept = c2.selectbox("Department", depts,
                                        index=depts.index(r["department"]) if r["department"] in depts else 0)
                new_sev = c3.selectbox("Severity", SEVERITIES, index=SEVERITIES.index(r["severity"]))
                note = st.text_area("Public note for citizens", value=r["admin_note"] or "")
                proof = st.file_uploader("Resolution proof photo (after work)", type=["jpg", "jpeg", "png", "webp"])
                if st.form_submit_button("💾 Save & notify citizens", type="primary"):
                    proof_bytes = compress_image(proof.getvalue()) if proof else None
                    update_issue(iid, new_status, note.strip(), user["username"], new_dept, new_sev, proof_bytes)
                    st.session_state.flash = f"Issue #{iid} updated and citizens notified."
                    st.rerun()
            with st.expander("🗑️ Danger zone"):
                if st.checkbox("I confirm this is spam / fake", key=f"del_ok_{iid}"):
                    if st.button("Delete issue permanently"):
                        delete_issue(iid)
                        st.session_state.flash = f"Issue #{iid} deleted."
                        st.rerun()

    with tabs[2]:
        open_df = df[df["status"].isin(OPEN_STATUSES)]
        ids = st.multiselect("Select issues", open_df["id"].tolist(),
                             format_func=lambda i: f"#{i} · {open_df.loc[open_df['id'] == i, 'title'].iloc[0]}")
        c1, c2 = st.columns([1, 2])
        bstatus = c1.selectbox("New status", STATUSES, key="bulk_status")
        bnote = c2.text_input("Note", key="bulk_note")
        if st.button("Apply to selected", disabled=not ids):
            bulk_update(ids, bstatus, bnote, user["username"])
            st.session_state.flash = f"{len(ids)} issue(s) updated."
            st.rerun()

    with tabs[3]:
        users = users_df()
        st.dataframe(users, hide_index=True)
        c1, c2, c3 = st.columns([2, 1, 1])
        uid = c1.selectbox("User", users["id"].tolist(),
                           format_func=lambda i: users.loc[users["id"] == i, "username"].iloc[0])
        role = c2.selectbox("Role", ["citizen", "admin"])
        if c3.button("Update role", disabled=uid == user["id"]):
            set_role(uid, role)
            st.session_state.flash = "Role updated."
            st.rerun()

    with tabs[4]:
        export = df.drop(columns=["has_image", "has_resolution_image"])
        st.download_button("⬇️ All issues (CSV)", export.to_csv(index=False), "civiceye_all_issues.csv", "text/csv")
        st.download_button("⬇️ All issues (JSON)", export.to_json(orient="records", indent=2),
                           "civiceye_all_issues.json", "application/json")
        summary = {
            "generated_at": now().isoformat(timespec="seconds"),
            "total": int(len(df)),
            "by_status": {k: int(v) for k, v in df["status"].value_counts().items()},
            "by_category": {k: int(v) for k, v in df["category"].value_counts().items()},
            "overdue_open": int(df[df["status"].isin(OPEN_STATUSES)]["overdue"].sum()),
        }
        st.download_button("⬇️ Summary report (JSON)", json.dumps(summary, indent=2), "civiceye_summary.json",
                           "application/json")
        st.json(summary)


# ----------------------------------------------------------------------------
# PAGE: ABOUT
# ----------------------------------------------------------------------------
def page_about():
    st.title(t("about"))
    st.markdown(f"""
**{APP_NAME}** is a crowdsourced civic issue reporting platform built as a final-year BTech project.

**Key features**
- 🔐 Secure login / signup (PBKDF2 password hashing), roles: citizen & admin
- 📸 Photo upload with auto-compression and **GPS extraction from photo EXIF**
- 🖱️ Click-on-map location picker, auto **zone** detection
- 🤖 Smart **auto-categorisation** + **urgency detection** from text
- 🔁 **Duplicate detection** using Haversine distance (same category within {DUPLICATE_RADIUS_M} m)
- 🏛️ Auto **department assignment** with **SLA** tracking and overdue alerts
- 📊 **Priority score** = severity + upvotes + age + urgency
- 🗺️ Interactive map, **hotspot heatmap**, "issues near me" search
- 👍 Upvotes (one per user), 💬 comments, 📜 status timeline, before/after photos
- 🔔 In-app notifications to reporter & supporters on every status change
- ⭐ Citizen satisfaction rating after resolution
- 🏆 Gamification: points, badges, leaderboard
- 📈 Analytics: trends, backlog, department scorecard, zone stats, SLA compliance
- 🛠️ Admin: priority queue, bulk update, user roles, CSV/JSON export
- 🚫 Spam protection (max {MAX_REPORTS_PER_HOUR} reports/hour), anonymous reporting
- 🌐 English / हिंदी interface

**Tech stack:** Python · Streamlit · SQLite · Pandas · PyDeck · Folium · Pillow
""")


{"home": page_home, "report": page_report, "map": page_map, "issues": page_issues, "track": page_track,
 "analytics": page_analytics, "leaderboard": page_leaderboard, "profile": page_profile, "admin": page_admin,
 "about": page_about}[page]()
