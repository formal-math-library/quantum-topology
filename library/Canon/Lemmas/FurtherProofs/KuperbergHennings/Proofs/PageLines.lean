/-
Lines which fill a page cut along slits.
-/
import Canon.Lemmas.Manifold.SpunDomain.Basic

/-!
# Lines which fill a page cut along slits

A fan of a handlebody spun from a planar domain projects to curves in the domain, which come down
from its highest point and end at the boundary or at the slits below the holes.  They are graphs
over the vertical direction, so they are described by functions of the label `l` of the line and
the height `y`.

## Main definitions

* `FurtherProofs.KuperbergHennings.PageLines f slit base top`: such families of lines.
-/

open scoped ContDiff Topology
open Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- **Lines which fill the domain `f < 0` cut along the slits** `slit`.  The line `l` is at the
height `y < 1` at the point `(pos (l, y), y)`, and it ends where it leaves the domain or where
`gap (l, y)` becomes zero, on a slit.  The points `base` are the upper ends of the slits, where the
lines need not be smooth, and `top` are the points above the holes.  The factor `spread` is such
that the surfaces `v₀ = S * spread` over the lines leave the spun domain transversally. -/
structure PageLines (f : Plane → ℝ) (slit base top : Set Plane) where
  /-- The first coordinate of the line `l` at the height `y`, as a function of `(l, y)`. -/
  pos : ℝ × ℝ → ℝ
  /-- The factor of the coordinate orthogonal to the page. -/
  spread : ℝ × ℝ → ℝ
  /-- The distance of the line from the slits, positive before the line reaches a slit. -/
  gap : ℝ × ℝ → ℝ
  contDiff_gap : ContDiff ℝ ∞ gap
  spread_pos : ∀ q, q.2 < 1 → 0 < spread q
  continuousAt_pos : ∀ q, q.2 < 1 → 0 ≤ gap q → ContinuousAt pos q
  continuousAt_spread : ∀ q, q.2 < 1 → 0 ≤ gap q → ContinuousAt spread q
  contDiffAt_pos : ∀ q, q.2 < 1 → 0 ≤ gap q → f !₂[pos q, q.2] ≤ 0 → !₂[pos q, q.2] ∉ base →
    ContDiffAt ℝ ∞ pos q
  contDiffAt_spread : ∀ q, q.2 < 1 → 0 ≤ gap q → f !₂[pos q, q.2] ≤ 0 → !₂[pos q, q.2] ∉ base →
    ContDiffAt ℝ ∞ spread q
  /-- The lines are ordered from the left to the right. -/
  fderiv_pos_pos : ∀ q, q.2 < 1 → 0 ≤ gap q → f !₂[pos q, q.2] ≤ 0 → !₂[pos q, q.2] ∉ base →
    0 < fderiv ℝ pos q (1, 0)
  /-- The surfaces over the lines leave the spun domain transversally. -/
  fderiv_rise_pos : ∀ q, q.2 < 1 → 0 ≤ gap q → f !₂[pos q, q.2] ≤ 0 → !₂[pos q, q.2] ∉ base →
    0 < fderiv ℝ (fun q => -f !₂[pos q, q.2] / spread q ^ 2) q (0, 1)
  /-- The lines reach the slits transversally. -/
  fderiv_gap_pos : ∀ q, q.2 < 1 → 0 ≤ gap q → gap q < 1 → 0 < fderiv ℝ gap q (0, 1)
  /-- A line which has not ended is inside the domain at all greater heights. -/
  lt_of_lt : ∀ l y y', y < y' → y' < 1 → 0 ≤ gap (l, y) → f !₂[pos (l, y), y] ≤ 0 →
    0 < gap (l, y') ∧ -f !₂[pos (l, y), y] / spread (l, y) ^ 2 <
      -f !₂[pos (l, y'), y'] / spread (l, y') ^ 2
  injective : ∀ l l' y, y < 1 → 0 < gap (l, y) → 0 < gap (l', y) → f !₂[pos (l, y), y] < 0 →
    pos (l, y) = pos (l', y) → l = l'
  /-- The lines fill the domain without the slits. -/
  exists_pos_eq : ∀ p : Plane, f p < 0 → p ∉ slit → p 1 < 1 ∧ ∃ l, 0 < gap (l, p 1) ∧
    pos (l, p 1) = p 0
  notMem_slit : ∀ q, q.2 < 1 → 0 < gap q → f !₂[pos q, q.2] < 0 → !₂[pos q, q.2] ∉ slit
  mem_slit : ∀ q, q.2 < 1 → gap q = 0 → f !₂[pos q, q.2] ≤ 0 → !₂[pos q, q.2] ∈ slit
  eq_zero_of_mem_base : ∀ p ∈ base, f p = 0
  /-- Near the upper end of a slit the lines do not come nearer to the slit when they go up. -/
  eventually_mul_fderiv_nonneg : ∀ p ∈ base, ∀ᶠ z in 𝓝 p, ∀ q, !₂[pos q, q.2] = z → 0 ≤ gap q →
    f z ≤ 0 → z ∉ base → 0 ≤ (z 0 - p 0) * fderiv ℝ pos q (0, 1)
  /-- Near the highest point the lines are the straight lines through this point. -/
  round : ∀ l y, 0 ≤ y → y < 1 → l * (1 - y) ≤ 2 * y - 1 → pos (l, y) = l * (1 - y) ∧
    spread (l, y) = 1 - y ∧ 1 ≤ gap (l, y) ∧ f !₂[l * (1 - y), y] = (l * (1 - y)) ^ 2 + y ^ 2 - 1
  /-- Above the holes the function decreases along the lines when one goes up. -/
  fderiv_nonpos_of_mem_top : ∀ q, q.2 < 1 → 0 ≤ gap q → f !₂[pos q, q.2] < 0 →
    !₂[pos q, q.2] ∈ top → fderiv ℝ (fun q => f !₂[pos q, q.2]) q (0, 1) ≤ 0

end FurtherProofs.KuperbergHennings

end
