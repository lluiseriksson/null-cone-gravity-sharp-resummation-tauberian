"""
Generate 3 publication-grade 300-DPI figures for Paper 103:
  1. fig1_dilogarithm_cusps_and_clausen.png:
     (a) Exact periodic Planckian cusps of Re A(s) at s_m = 1/(pi*m) vs exact macroscopic degree-4 polynomial (s >= 1/pi);
     (b) Im A(s) Clausen-Bernoulli non-asymptotic two-sided bracket width across s in [0.5, 20] for M=1,2,4,6.
  2. fig2_tauberian_beta_and_sign_barrier.png:
     (a) Universal Golden-Ratio clock-variance ceiling Var_infty(U) <= phi^{-5} ~ 0.09017 vs q in (0,1), marking
         Pure Gravity (257/302), Einstein-Maxwell (244/289), Standard Model (49/61), and EYM boundary (nV=19: 2/11);
     (b) 4D Matter-Content Sign-Barrier phase diagram (c_mass vs n_V for pure EYM, SM, Einstein-Maxwell, SU(5), SO(10)).
  3. fig3_focusing_and_shear_uv_cutoff.png:
     (a) Appendix D.3 focusing entropy constant sharpening (optimal C^{1/4} vs Chandrasekaran's linear-in-C Eq. D.46b)
         and symplectic-area tightening (e*log R vs e*(1+log R));
     (b) Exponential decay of two-sided shear and Raychaudhuri area-fluctuation UV-cutoff error vs Lambda (Eqs. 5.76-5.77).
"""

from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT.joinpath("paper", "figures")
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.15), gridspec_kw={"wspace": 0.28})

    # Panel (a): 2*s^2 * Re A(s) = pi^2/6 - (pi/2)*theta_mod + theta_mod^2/4 showing periodic Planckian cusps
    s_grid = np.linspace(0.115, 2.2, 2500)
    theta = 2.0 / s_grid
    theta_mod = np.mod(theta, 2.0 * np.pi)
    re_scaled = (np.pi ** 2) / 6.0 - 0.5 * np.pi * theta_mod + 0.25 * (theta_mod ** 2)
    # Macroscopic degree-4 polynomial continuation (m=0)
    s_macro = np.linspace(1.0 / np.pi, 2.2, 800)
    re_macro = (np.pi ** 2) / 6.0 - np.pi / s_macro + 1.0 / (s_macro ** 2)

    ax1.axvspan(0.115, 1.0 / np.pi, color="#fdecea", alpha=0.50, label="Planckian cusp zone ($s < 1/\\pi$)")
    ax1.plot(s_grid, re_scaled, color="#1565c0", lw=1.7, label="Exact $2s^2\\,\\mathrm{Re}\\,\\mathcal{A}(s)$ (all $s>0$)")
    ax1.plot(s_macro, re_macro, "--", color="#2e7d32", lw=2.0, label="Exact $O(G_N^4)$ collapse ($s \\geq 1/\\pi$)")
    for m in (1, 2):
        sm = 1.0 / (np.pi * m)
        ax1.axvline(sm, color="#c62828", ls=":", lw=1.15)
    ax1.scatter([1.0 / np.pi, 1.0 / (2.0 * np.pi)], [(np.pi ** 2) / 6.0] * 2, color="#c62828", s=45, zorder=6)
    ax1.scatter([2.0 / np.pi], [-(np.pi ** 2) / 12.0], color="#6a1b9a", marker="D", s=48, zorder=6,
                label="Global min $s = 2/\\pi$ ($-\\pi^2/12$)")
    ax1.axhline(0.0, color="k", ls="-", lw=0.8, alpha=0.5)
    ax1.annotate("1st cusp $s_1 = 1/\\pi$\n$\\Delta(\\mathrm{Re}\\,\\mathcal{A})' = -\\pi^5$",
                 xy=(1.0 / np.pi, (np.pi ** 2) / 6.0), xytext=(0.58, 1.48),
                 arrowprops=dict(arrowstyle="->", color="#c62828", lw=1.1),
                 fontsize=7.9, color="#b71c1c", fontweight="bold")

    ax1.set_xlim(0.115, 2.2)
    ax1.set_ylim(-1.15, 2.15)
    ax1.set_xlabel("Dimensionless horizon area $s = A / (4 G_N \\hbar)$")
    ax1.set_ylabel("Rescaled real part $2 s^2\\,\\mathrm{Re}\\,\\mathcal{A}(s)$")
    ax1.set_title("(a) Higher-Loop Collapse & Planckian Cusps")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.5)
    ax1.grid(alpha=0.22)

    # Panel (b): Clausen-Bernoulli non-asymptotic remainder bound width for Im A(s)
    s_vals = np.linspace(0.55, 12.0, 400)
    # Exact |B_{2n}| / (2n*(2n+1)!) * 2^{2n} for n=1..7
    c_exact = [
        1.0 / 18.0,
        1.0 / 900.0,
        1.0 / 19845.0,
        1.0 / 340200.0,
        1.0 / 5189184.0,
        691.0 / 51090942171.70944,  # compute exactly via sympy-free formula below
    ]
    # Exact Bernoulli numbers B_2..B_14
    B_even = {2: 1/6, 4: 1/30, 6: 1/42, 8: 1/30, 10: 5/66, 12: 691/2730, 14: 7/6}
    def c_n(n: int) -> float:
        return (B_even[2 * n] / (2 * n * math.factorial(2 * n + 1))) * (2 ** (2 * n))

    colors = {1: "#d84315", 2: "#ef6c00", 4: "#1565c0", 6: "#2e7d32"}
    for M in (1, 2, 4, 6):
        c_next = c_n(M + 1)
        width = (c_next / (s_vals ** (2 * M + 5))) / (1.0 - 1.0 / ((np.pi * s_vals) ** 2))
        ax2.semilogy(s_vals, width, lw=2.0, color=colors[M], label=f"Truncation $M={M}$ ($O(s^{{-{2*M+5}}})$)")

    ax2.axvline(1.0, color="k", ls="--", lw=1.0, alpha=0.6)
    ax2.text(1.18, 2e-20, "$s=1$", fontsize=8.0, color="#333333")
    ax2.set_xlim(0.5, 12.0)
    ax2.set_ylim(1e-22, 1e1)
    ax2.set_xlabel("Dimensionless horizon area $s$")
    ax2.set_ylabel("Guaranteed bracket width on $\\mathrm{Im}\\,\\mathcal{A}(s)$")
    ax2.set_title("(b) Non-Asymptotic Clausen\u2013Bernoulli Brackets")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=7.8)
    ax2.grid(alpha=0.22)

    fig.subplots_adjust(left=0.07, right=0.98, bottom=0.14, top=0.90, wspace=0.28)
    fig.savefig(FIG_DIR.joinpath("fig1_dilogarithm_cusps_and_clausen.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.15), gridspec_kw={"wspace": 0.28})

    # Panel (a): Universal clock variance Var_infty(U) = q*(1-q)^2/(2-q) vs q in (0,1)
    q_grid = np.linspace(0.001, 0.999, 800)
    var_grid = q_grid * ((1.0 - q_grid) ** 2) / (2.0 - q_grid)
    phi_inv2 = (3.0 - math.sqrt(5.0)) / 2.0
    phi_m5 = (5.0 * math.sqrt(5.0) - 11.0) / 2.0

    ax1.plot(q_grid, var_grid, color="#1565c0", lw=2.2, label="$\\mathrm{Var}_\\infty(U) = q(1-q)^2 / (2-q)$")
    ax1.axhline(phi_m5, color="#c62828", ls="--", lw=1.4, label=f"Golden ceiling $\\varphi^{{-5}} \\approx {phi_m5:.5f}$")
    ax1.scatter([phi_inv2], [phi_m5], color="#c62828", marker="*", s=120, zorder=7)

    pts = [
        ("EYM $n_V{=}19$", 2 / 11, "#6a1b9a", (-18, -22)),
        ("SM (massless)", 49 / 61, "#00897b", (-82, 12)),
        ("Pure Gravity", 257 / 302, "#2e7d32", (-82, -22)),
    ]
    for lbl, qv, col, ofs in pts:
        vv = qv * ((1 - qv) ** 2) / (2 - qv)
        ax1.scatter([qv], [vv], color=col, s=58, zorder=6)
        ax1.annotate(lbl, xy=(qv, vv), xytext=ofs, textcoords="offset points",
                     arrowprops=dict(arrowstyle="->", color=col, lw=1.0),
                     fontsize=7.9, color=col, fontweight="bold")
    ax1.annotate("Unique max at $q_* = \\varphi^{-2}$\n($\\alpha_* = \\varphi^{-1}$)",
                 xy=(phi_inv2, phi_m5), xytext=(0.03, 0.098),
                 arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.0),
                 fontsize=7.9, color="#b71c1c", fontweight="bold")

    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 0.118)
    ax1.set_xlabel("Limiting clock ratio $q = \\alpha / (\\alpha + 1)$")
    ax1.set_ylabel("Limiting clock variance $\\mathrm{Var}_\\infty(\\hat{\\bar u}_* / \\ell)$")
    ax1.set_title("(a) Universal Golden-Ratio Clock-Variance Ceiling")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=7.6)
    ax1.grid(alpha=0.22)

    # Panel (b): 4D Matter-Content Sign Barrier (c_mass vs n_V for pure EYM + benchmark points)
    nV_grid = np.arange(0, 32)
    c_eym = (424.0 - 26.0 * nV_grid) / 180.0

    ax2.axhspan(-0.5, 2.7, color="#e8f5e9", alpha=0.52, label="Admissible ($c_{\\mathrm{mass}} > -1/2$, $q\\in(0,1)$)")
    ax2.axhspan(-2.4, -0.5, color="#fdecea", alpha=0.58, label="Forbidden Sign Barrier ($c_{\\mathrm{mass}} \\leq -1/2$)")
    ax2.axhline(-0.5, color="#b71c1c", ls="--", lw=1.6, label="Exact clock barrier $c_{\\mathrm{mass}} = -1/2$")
    ax2.plot(nV_grid, c_eym, "-o", color="#1565c0", lw=1.8, ms=3.8, label="Pure EYM ($n_S=n_F=0$)")

    # Highlight key models
    ax2.scatter([0], [106 / 45], color="#2e7d32", marker="D", s=62, zorder=7)
    ax2.annotate("Pure Gravity ($106/45$)", xy=(0, 106 / 45), xytext=(3.8, 2.30),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=1.0), fontsize=7.8, color="#1b5e20", fontweight="bold")
    ax2.scatter([12], [37 / 24], color="#00897b", marker="*", s=115, zorder=8)
    ax2.annotate("Massless SM ($37/24$)", xy=(12, 37 / 24), xytext=(15.5, 1.72),
                 arrowprops=dict(arrowstyle="->", color="#00897b", lw=1.0), fontsize=7.8, color="#00695c", fontweight="bold")
    ax2.scatter([19, 20], [-7 / 18, -8 / 15], color=["#2e7d32", "#c62828"], s=58, zorder=7)
    ax2.annotate("Sharp cutoff:\n$n_V=19$ pass / $n_V=20$ fail", xy=(19.5, -0.46), xytext=(19.2, 0.25),
                 arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.1), fontsize=7.7, color="#b71c1c", fontweight="bold")
    ax2.scatter([24], [-10 / 9], color="#c62828", marker="X", s=70, zorder=8)
    ax2.annotate("Pure $SU(5)$\n($n_V=24$)", xy=(24, -10 / 9), xytext=(22.5, -2.12),
                 arrowprops=dict(arrowstyle="->", color="#c62828", lw=1.0), fontsize=7.7, color="#b71c1c", fontweight="bold")

    ax2.set_xlim(-1, 31)
    ax2.set_ylim(-2.35, 2.75)
    ax2.set_xlabel("Number of massless gauge vectors $n_V$")
    ax2.set_ylabel("Fixed-mass log coefficient $c_{\\mathrm{mass}}$")
    ax2.set_title("(b) 4D Matter-Content Sign Barrier ($n_V \\leq 19$ in EYM)")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=7.2)
    ax2.grid(alpha=0.22)

    fig.subplots_adjust(left=0.07, right=0.98, bottom=0.14, top=0.90, wspace=0.28)
    fig.savefig(FIG_DIR.joinpath("fig2_tauberian_beta_and_sign_barrier.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.15), gridspec_kw={"wspace": 0.28})

    # Panel (a): Focusing entropy constant sharpening (log-log) vs mode-counting constant C
    C_grid = np.logspace(-1, 2.2, 300)
    K_grid = (np.pi ** 4 / 15.0) * C_grid
    sub_const = 1.0 + K_grid
    opt_const = (4.0 * np.pi / (3.0 * (5.0 ** 0.25))) * (C_grid ** 0.25)

    ax1.loglog(C_grid, sub_const, "--", color="#c62828", lw=2.0, label="Eq. (D.46b) $\\beta=(s^3/Q_*)^{1/4}$: $1 + \\frac{\\pi^4}{15}C$")
    ax1.loglog(C_grid, opt_const, "-", color="#2e7d32", lw=2.2, label="Optimal $\\beta^*$ (Thm. 3a): $\\frac{4\\pi}{3\\cdot 5^{1/4}} C^{1/4}$")
    ax1.fill_between(C_grid, opt_const, sub_const, color="#e8f5e9", alpha=0.55)
    ax1.annotate("$C=1$: $2.68\\times$ sharper", xy=(1.0, 2.8012), xytext=(0.14, 16.0),
                 arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=1.1),
                 fontsize=8.0, color="#1b5e20", fontweight="bold")
    ax1.annotate("$C=100$: $73.4\\times$ sharper", xy=(100.0, 8.858), xytext=(9.5, 3.0),
                 arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=1.1),
                 fontsize=8.0, color="#1b5e20", fontweight="bold")

    ax1.set_xlim(0.1, 160)
    ax1.set_ylim(1.0, 1500)
    ax1.set_xlabel("Mode-counting prefactor $C$ in $N(\\nu) \\leq C(s\\nu)^3$")
    ax1.set_ylabel("Prefactor of $(s Q_*)^{3/4}$ in $\\log d(s)$")
    ax1.set_title("(a) Optimal Focusing Entropy Prefactor ($C^{1/4}$ vs $C$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=7.6)
    ax1.grid(alpha=0.22, which="both")

    # Panel (b): Exponential decay of two-sided shear & Raychaudhuri UV-cutoff error vs Lambda
    Lam = np.linspace(0.5, 8.0, 300)
    tail = (2.0 * np.exp(-np.pi * Lam) / (1.0 - np.exp(-2.0 * np.pi * Lam))) * (Lam / np.pi + 1.0 / (np.pi ** 2))
    for (uL, uR, col, ls, lbl) in (
        (1.0, 1.0, "#1565c0", "-", "Symmetric cut $u_L = u_R$ (factor $4$)"),
        (1.0, 5.0, "#ef6c00", "--", "Boosted cut $u_R/u_L = 5$ (factor $36/5$)"),
        (1.0, 10.0, "#6a1b9a", ":", "Boosted cut $u_R/u_L = 10$ (factor $121/10$)"),
    ):
        gfac = ((uL + uR) ** 2) / (uL * uR)
        delta = gfac * tail
        raych = 2.0 * delta + delta ** 2
        ax2.semilogy(Lam, raych, ls=ls, color=col, lw=2.0, label=lbl)

    ax2.axhline(1e-6, color="#333333", ls="-.", lw=0.9, alpha=0.65)
    ax2.text(0.75, 2.2e-6, "$10^{-6}$ relative accuracy", fontsize=7.7, color="#333333")
    ax2.set_xlim(0.5, 8.0)
    ax2.set_ylim(1e-10, 5e1)
    ax2.set_xlabel("Dimensionless graviton frequency cutoff $\\Lambda$")
    ax2.set_ylabel("Guaranteed Raychaudhuri relative error bound")
    ax2.set_title("(b) Exponential Convergence of Two-Sided Area Correlator")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=7.6)
    ax2.grid(alpha=0.22)

    fig.subplots_adjust(left=0.07, right=0.98, bottom=0.14, top=0.90, wspace=0.28)
    fig.savefig(FIG_DIR.joinpath("fig3_focusing_and_shear_uv_cutoff.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 300-DPI figures for Paper 103 in", FIG_DIR)
