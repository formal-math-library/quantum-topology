/-
The plane model of a slide: three level curves and the region between them.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The plane model of a slide

The zero sets of `Y ^ 2 - a X`, of `Y ^ 2 - (r ^ 2 - (X - m) ^ 2)` and of `Y ^ 2 - q X` in the
plane with coordinates `X + Y i` are the slid curve, the circle it slides over and the new curve.
The first lies on the left of `X = r₁`, where it crosses the axis, the circle on the right of it,
and the new curve goes round both.  One compact set holds the region between the three where the
first and the third differ.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsSlidePlane`: the model.
* `FloerTheory.BorderedUniqueness.Lower.roundLevel`: band coordinates about the circle.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The coordinates `(u, t)` about the circle of centre `m` and radius `r`: the circle of squared
radius `r ^ 2 + κ * arctan t` traversed clockwise. -/
def roundLevel (m r κ : ℝ) (p : ℝ × ℝ) : ℂ :=
  m + (√(r ^ 2 + κ * Real.arctan p.2) : ℝ) * Complex.exp ((-p.1 : ℝ) * Complex.I)

/-- **The plane model of a slide** of the curve `z.im ^ 2 = a z.re` over the circle of centre `m`
and radius `r` to the curve `z.im ^ 2 = q z.re`, in the open set `O`, the region between the
curves lying in the compact set `C` where the first and the last differ. -/
structure IsSlidePlane (a q : ℝ → ℝ) (m r r₁ : ℝ) (O C : Set ℂ) : Prop where
  /-- The slid curve is smooth. -/
  contDiff_left : ContDiff ℝ ∞ a
  /-- The new curve is smooth. -/
  contDiff_new : ContDiff ℝ ∞ q
  /-- The circle has positive radius. -/
  pos : 0 < r
  /-- The slid curve crosses the axis on the left of the circle. -/
  lt : r₁ < m - r
  /-- It crosses at `r₁`. -/
  left_root : a r₁ = 0
  /-- It crosses squarely. -/
  left_deriv : deriv a r₁ < 0
  /-- It has no point further right. -/
  left_neg : ∀ X, r₁ < X → a X < 0
  /-- The new curve stays away from the axis over the gap and the circle. -/
  new_pos : ∀ X ∈ Icc r₁ (m + r), 0 < q X
  /-- It goes round the circle. -/
  circle_lt_new : ∀ X ∈ Icc (m - r) (m + r), r ^ 2 - (X - m) ^ 2 < q X
  /-- It goes round the slid curve. -/
  left_le_new : ∀ X, X < r₁ → 0 ≤ a X → a X ≤ q X
  /-- On the left every mean of the two curves crosses the axis increasingly. -/
  deriv_pos_of_root : ∀ X < r₁, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * q X + t * a X = 0 →
    0 < (1 - t) * deriv q X + t * deriv a X
  /-- On the right every mean of the new curve and a circle about `m` crosses decreasingly. -/
  deriv_neg_of_root : ∀ X > m, ∀ d ≥ 0, ∀ t ∈ Icc (0 : ℝ) 1,
    (1 - t) * q X + t * (r ^ 2 - (X - m) ^ 2 + d) = 0 →
      (1 - t) * deriv q X - t * (2 * (X - m)) < 0
  /-- The domain is open. -/
  isOpen : IsOpen O
  /-- The region is compact. -/
  isCompact : IsCompact C
  /-- The region lies in the domain. -/
  subset : C ⊆ O
  /-- Between the curves the first and the last agree off the region. -/
  mem_region : ∀ z : ℂ, a z.re ≤ z.im ^ 2 → r ^ 2 - (z.re - m) ^ 2 ≤ z.im ^ 2 →
    z.im ^ 2 ≤ q z.re → z ∈ C ∨ q z.re = a z.re

end FloerTheory.BorderedUniqueness.Lower

end
