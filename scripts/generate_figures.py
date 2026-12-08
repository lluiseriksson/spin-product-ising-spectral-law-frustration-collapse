#!/usr/bin/env python3
"""Generate publication-grade 2-panel figures (PDF + 300-DPI PNG) for Cycle 32
(ARR-2026-673TF4ED8A9Z3TRY)."""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent.parent / "paper"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def biclique_omega_c(p, m):
    B = np.zeros((m + 1, m + 1))
    for r in range(m):
        val = p * np.sqrt((r + 1) * (m - r)) / ((p + r) * (p + r + 1))
        B[r, r + 1] = B[r + 1, r] = val
    lmax = float(np.max(np.linalg.eigvalsh(B)))
    return 1.0 / lmax


def finite_omega_curv_dicke(p, m, Omega):
    """Exact minimum eigenvalue of D + Omega * D^{-1/2} (p * 2 J_x) D^{-1/2} on Dicke subspace."""
    M = np.zeros((m + 1, m + 1))
    for r in range(m + 1):
        M[r, r] = p + r
    for r in range(m):
        v = Omega * p * np.sqrt((r + 1) * (m - r)) / np.sqrt((p + r) * (p + r + 1))
        M[r, r + 1] = M[r + 1, r] = v
    return float(np.min(np.linalg.eigvalsh(M)))


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Panel (a): Degree scaling — Ferromagnetic ceiling vs Ramanujan vs Orthogonal Star Floor
    ds = np.linspace(1, 32, 300)
    ferro_bip = ds / np.sqrt(2.0)
    star_floor = ds / np.sqrt(ds + 1.0)
    ram_ub = 2.0 * np.sqrt(ds * np.maximum(ds - 1.0, 0.0) / (ds + 1.0))

    # K_n ferromagnetic for n = d + 1
    d_ints = np.arange(2, 33)
    kn_ferro = [max(np.sqrt(p * (d + 1 - p) ** 2 / (d + 1)) for p in range(1, d + 1)) for d in d_ints]

    ax1.fill_between(ds, star_floor, ram_ub, color="#d9eaf7", alpha=0.55,
                     label=r"Ramanujan frustration band $[\frac{d}{\sqrt{d+1}},\, 2\sqrt{\frac{d(d-1)}{d+1}}]$")
    ax1.plot(ds, ferro_bip, color="#b2182b", lw=2.2,
             label=r"Ferro bipartite ceiling $\frac{d}{\sqrt{2}}$ ($Q_d^+, K_{d,d}^+$)")
    ax1.plot(d_ints, kn_ferro, color="#ef8a62", lw=1.8, ls="--",
             label=r"Ferro complete $K_{d+1}^+$ ($\sim \frac{2}{3\sqrt{3}}\,d$)")
    ax1.plot(ds, ram_ub, color="#2166ac", lw=1.7, ls="-.",
             label=r"MSS Ramanujan barrier $2\sqrt{\frac{d(d-1)}{d+1}}$")
    ax1.plot(ds, star_floor, color="#1b7837", lw=2.3,
             label=r"Exact orthogonal floor $\frac{d}{\sqrt{d+1}}$ ($Q_d^\pi, K_{d,d}^{H_d}, K_{d+1}^{\mathrm{Paley}}$)")

    # Exact certified markers
    cert_d_had = [2, 4, 8, 12, 16, 24, 32]
    ax1.scatter(cert_d_had, [d / np.sqrt(d + 1.0) for d in cert_d_had],
                color="#1b7837", s=34, zorder=5, edgecolors="black", linewidths=0.5)
    cert_d_paley = [4, 5, 8, 12, 16, 24, 28]
    ax1.scatter(cert_d_paley, [d / np.sqrt(d + 1.0) for d in cert_d_paley],
                marker="D", color="#ffd92f", s=24, zorder=6, edgecolors="black", linewidths=0.5,
                label=r"Certified $Q_d^\pi$, $K_{d,d}^{H_d}$, Paley/Conf $K_{d+1}^\sigma$")

    ax1.set_xlabel(r"Vertex degree $d$")
    ax1.set_ylabel(r"Entanglement collapse slope $\kappa_{\mathrm{ent}}(G,\sigma)$")
    ax1.set_title(r"(a) Universal Degree Ceiling vs.\ Orthogonal Frustration Collapse")
    ax1.set_xlim(1, 32.5)
    ax1.set_ylim(0, 24)
    ax1.grid(alpha=0.25, ls=":")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Sharp First-Order GHZ-to-Star Phase Transition on Signed K_{2,m}^{(k)}
    ms = [4, 6, 12, 40]
    colors = ["#7570b3", "#d95f02", "#1b9e77", "#e7298a"]
    for m, col in zip(ms, colors):
        ks = np.arange(0, m // 2 + 1)
        fracs = ks / m
        star_val = m / np.sqrt(m + 1.0)
        vals = [max(star_val, np.sqrt(2.0 * (m - k) ** 2 / (m - k + 2.0))) / star_val for k in ks]
        ax2.plot(fracs, vals, marker="o", ms=4.2 if m <= 12 else 2.6, lw=1.8, color=col,
                 label=fr"$K_{{2,{m}}}^{{(k)}}$ ($m={m}$)")

    ax2.axvline(0.5, color="#222222", ls="--", lw=1.4,
                label=r"Asymptotic $k_c/m \to \frac{1}{2}$ ($r_c \in (\frac{m}{2}+1, \frac{m}{2}+\frac{3}{2})$)")
    ax2.axhline(1.0, color="#666666", ls=":", lw=1.1)
    ax2.text(0.06, 1.32, "GHZ-dominated\nphase ($A=L$)", fontsize=8.8, color="#333333",
             bbox=dict(boxstyle="round,pad=0.25", fc="#fff8e7", ec="#ccaa66", alpha=0.9))
    ax2.text(0.285, 1.028, r"Star-locked ($k \geq \frac{m}{2}-\frac{3}{2}$)", fontsize=8.4, color="#1b7837",
             bbox=dict(boxstyle="round,pad=0.22", fc="#edf8ee", ec="#1b7837", alpha=0.9))

    ax2.set_xlabel(r"Minority-sign frustration fraction $k/m \in [0, \frac{1}{2}]$")
    ax2.set_ylabel(r"Normalized collapse ratio $\kappa_{\mathrm{ent}}(K_{2,m}^{(k)}) / \kappa_{\mathrm{ent}}(S_m)$")
    ax2.set_title(r"(b) Sharp GHZ-to-Star Frustration Phase Transition on $K_{2,m}^{(k)}$")
    ax2.set_xlim(-0.01, 0.51)
    ax2.set_ylim(0.96, 1.44)
    ax2.grid(alpha=0.25, ls=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig1_frustration_saturation_and_k2m_transition.pdf", bbox_inches="tight")
    fig.savefig(OUT_DIR / "fig1_frustration_saturation_and_k2m_transition.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Panel (a): Finite-Omega Curvature Trajectories on K_{3,3}^+ (Star vs GHZ Scale Reversal)
    Oms = np.linspace(0.0, 5.5, 220)
    k_star_3 = [finite_omega_curv_dicke(1, 3, om) for om in Oms]
    k_ghz_3 = [finite_omega_curv_dicke(3, 3, om) for om in Oms]
    k_star_2 = [finite_omega_curv_dicke(1, 2, om) for om in Oms]
    k_ghz_2 = [finite_omega_curv_dicke(2, 2, om) for om in Oms]

    ax1.axhline(0.0, color="#444444", lw=1.0, ls=":")
    ax1.plot(Oms, k_star_3, color="#1b7837", lw=2.1, label=r"$K_{3,3}^+$ Star cut ($p=1$, $\Omega_c \approx 1.076$)")
    ax1.plot(Oms, k_ghz_3, color="#b2182b", lw=2.1, label=r"$K_{3,3}^+$ GHZ cut ($p=3$, $\Omega_c \approx 1.863$)")
    ax1.plot(Oms, k_star_2, color="#1b7837", lw=1.5, ls="--", alpha=0.75,
             label=r"$C_4=K_{2,2}^+$ Star cut ($\Omega_c = 3/\sqrt{5}\approx 1.342$)")
    ax1.plot(Oms, k_ghz_2, color="#b2182b", lw=1.5, ls="--", alpha=0.75,
             label=r"$C_4=K_{2,2}^+$ GHZ cut ($\Omega_c \approx 1.897$)")

    # Highlight scale-reversal crossing on K_{3,3}^+
    diff3 = np.array(k_ghz_3) - np.array(k_star_3)
    idx_cross = int(np.argmin(np.abs(diff3[10:]))) + 10
    ax1.scatter([Oms[idx_cross]], [k_ghz_3[idx_cross]], color="black", s=45, zorder=6)
    ax1.annotate(fr"GHZ overtakes Star ($\Omega\approx {Oms[idx_cross]:.2f}$)",
                 xy=(Oms[idx_cross], k_ghz_3[idx_cross]),
                 xytext=(Oms[idx_cross] - 1.9, k_ghz_3[idx_cross] - 2.6),
                 arrowprops=dict(arrowstyle="->", color="black", lw=1.0),
                 fontsize=8.5, bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#888888"))

    ax1.set_xlabel(r"Driving amplitude $\Omega$ ($\gamma = 1$, $|J|=1$)")
    ax1.set_ylabel(r"Cut-block entropic Ricci curvature $\kappa_{A,+}(\Omega)$")
    ax1.set_title(r"(a) Exact Finite-$\Omega$ Star-vs-GHZ Scale Reversal ($C_4, K_{3,3}^+$)")
    ax1.set_xlim(0, 5.5)
    ax1.set_ylim(-8.5, 3.3)
    ax1.grid(alpha=0.25, ls=":")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)

    # Panel (b): Scaling of Omega_c(d) on Stars S_d vs Macroscopic GHZ K_{d,d}^+
    ds = np.array([1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128])
    oc_stars = [biclique_omega_c(1, int(d)) for d in ds]
    oc_ghzs = [biclique_omega_c(int(d), int(d)) for d in ds]
    d_cont = np.logspace(0, np.log10(128), 200)
    lb_cliff = np.sqrt(d_cont + 1.0) / d_cont
    ub_cliff = 2.0 / np.sqrt(d_cont)

    ax2.fill_between(d_cont, lb_cliff, ub_cliff, color="#d9f0d3", alpha=0.65,
                     label=r"Exact Clifford sandwich $[\frac{\sqrt{d+1}}{d},\, \frac{2}{\sqrt{d}}]$")
    ax2.plot(d_cont, lb_cliff, color="#1b7837", lw=1.2, ls=":")
    ax2.plot(d_cont, ub_cliff, color="#1b7837", lw=1.2, ls="--")
    ax2.loglog(ds, oc_stars, "o-", color="#1b7837", lw=2.0, ms=4.5,
               label=r"1-body Star onset $\Omega_c(S_d) \sim (0.5565\sqrt{d})^{-1}$")
    ax2.loglog(ds, oc_ghzs, "s-", color="#b2182b", lw=2.0, ms=4.5,
               label=r"Macroscopic GHZ onset $\Omega_c(K_{d,d}^{\mathrm{GHZ}}) \to O(1)$")

    ax2.set_xlabel(r"Vertex degree $d$ (log scale)")
    ax2.set_ylabel(r"Curvature-loss threshold $\Omega_c$ (log scale)")
    ax2.set_title(r"(b) $\Omega_c(d)$ Scaling: $O(d^{-1/2})$ Star Collapse vs.\ $O(1)$ GHZ Onset")
    ax2.set_xlim(0.9, 145)
    ax2.set_ylim(0.08, 3.0)
    ax2.grid(True, which="both", alpha=0.25, ls=":")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig2_finite_omega_scale_reversal.pdf", bbox_inches="tight")
    fig.savefig(OUT_DIR / "fig2_finite_omega_scale_reversal.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_GENERATED_OK")
