/-
The modulus of the eigenvalue of the longitude of the figure-eight knot.
-/
import Canon.Lemmas.Hyperbolic.FigureEightLongitude

/-!
# The modulus of the root `l = c - √(c² - 1)` for the figure-eight knot

For `c = cos 4y - cos 2y - 1`, a number at most `1`, the root `l = c - √(c² - 1)` of `l + l⁻¹ = 2c`
has modulus at least `1`, for every real `y`.
-/

open Real

namespace Hyperbolic.FigureEightLongitude

/-- The complex root `l = c - √(c² - 1)` has modulus at least `1`, for every real `y`. -/
theorem one_le_norm {Z : ℝ → ℂ}
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (y : ℝ) : 1 ≤ ‖Z y‖ := by
  rcases le_or_gt ((cos (4 * y) - cos (2 * y) - 1) ^ 2) 1 with h | h
  · exact (norm_eq_one_of_sq_le hZ h).ge
  · have hc : cos (4 * y) - cos (2 * y) - 1 ≤ 1 := by
      rw [coeff_eq]
      nlinarith [Real.cos_le_one (2 * y), Real.neg_one_le_cos (2 * y)]
    have h0 : √(1 - (cos (4 * y) - cos (2 * y) - 1) ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [complex_eq hZ, h0, Complex.ofReal_zero, zero_mul, sub_zero, Complex.norm_real,
      Real.norm_eq_abs]
    have hs := Real.sqrt_nonneg ((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1)
    generalize cos (4 * y) - cos (2 * y) - 1 = c at *
    have hc1 : c < -1 := by
      by_contra hge
      nlinarith
    rw [abs_of_neg (by linarith)]
    linarith

end Hyperbolic.FigureEightLongitude
