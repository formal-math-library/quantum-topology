/-
The secants of a closed curve of the plane, by slopes.
-/
import Canon.Lemmas.Teichmuller.Umlaufsatz
import Mathlib.Analysis.Calculus.DSlope

/-!
# The secants of a closed curve

In the proof that the tangent of a simple closed curve makes one turn, the mean slope of a smooth
curve between two times is Mathlib's `dslope`: the slope of the chord, and the velocity if the times
are equal.  The secant is a combination of two such slopes, which for a closed curve is a positive
multiple of the displacement.

## Main results

* `Published2.Links.Umlaufsatz.meanSlope_eq_dslope`: the mean slopes.
* `Published2.Links.Umlaufsatz.secant_eq_dslope`: the secants as combinations of slopes.
* `Published2.Links.Umlaufsatz.secant_eq_smul`: the secants of a closed curve.
-/

namespace Published2.Links.Umlaufsatz

open Teichmuller.Umlaufsatz

variable {c : ℝ → ℂ}

/-- **Mean slopes.**  For a continuously differentiable curve the mean slope between two times is
the slope of the chord, and the velocity if the times are equal. -/
theorem meanSlope_eq_dslope (hc : ContDiff ℝ 1 c) (s t : ℝ) : meanSlope c s t = dslope c s t := by
  rcases eq_or_ne t s with rfl | h
  · rw [meanSlope_self, dslope_same]
  · have h0 : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)
    rw [dslope_of_ne _ h, slope_def_module, ← sub_mul_meanSlope hc, ← Complex.real_smul,
      inv_smul_smul₀ (sub_ne_zero.2 h)]

/-- **Secants.**  For a continuously differentiable curve the secant between the times `s` and `t`
is the combination of the slopes from `s` to `t` and from `s + 1` to `t` with the coefficients
`1 - (t - s)` and `-(t - s)`. -/
theorem secant_eq_dslope (hc : ContDiff ℝ 1 c) (s t : ℝ) :
    secant c s t = (1 - (t - s)) • dslope c s t - (t - s) • dslope c (s + 1) t := by
  rw [secant, meanSlope_eq_dslope hc, meanSlope_eq_dslope hc, Complex.real_smul, Complex.real_smul]

/-- The secant of a closed curve of period one between two different times of one period is a
positive multiple of the displacement. -/
theorem secant_eq_smul (hc : ContDiff ℝ 1 c) (hp : Function.Periodic c 1) {s t : ℝ} (h0 : s < t)
    (h1 : t < s + 1) :
    secant c s t = ((1 - (t - s)) / (t - s) + (t - s) / (1 - (t - s))) • (c t - c s) := by
  have h2 : (t - (s + 1))⁻¹ = -(1 - (t - s))⁻¹ := by
    rw [← inv_neg]
    ring_nf
  rw [secant_eq_dslope hc, dslope_of_ne _ h0.ne', dslope_of_ne _ h1.ne, slope_def_module,
    slope_def_module, hp s, h2, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

end Published2.Links.Umlaufsatz
