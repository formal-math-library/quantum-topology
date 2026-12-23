/-
Points of the unit circle by their real and imaginary parts, and their distance from `1`.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Points of the unit circle and their distance from `1`

* `InstantonFloer.circlePoint a b h`: the point `a + b i` of the unit circle, `a ^ 2 + b ^ 2 = 1`.
* `InstantonFloer.norm_sq_coe_sub_one`: on the unit circle `‖z - 1‖ ^ 2 = 2 - 2 Re z`.
* `InstantonFloer.circleHalfAway`, `InstantonFloer.circleQuarterAway`: the points
  `7/8 + (√15/8) i` and `31/32 + (3√7/32) i`, at distance `1/2` and `1/4` from `1`.
-/

namespace InstantonFloer

/-- The point `a + b i` of the unit circle, for `a ^ 2 + b ^ 2 = 1`. -/
def circlePoint (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (by rw [Complex.sq_norm, Complex.normSq_mk, ← h]; ring))⟩

theorem coe_circlePoint (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (circlePoint a b h : ℂ) = ⟨a, b⟩ :=
  rfl

/-- On the unit circle the squared distance from `1` is `2 - 2 Re z`. -/
theorem norm_sq_coe_sub_one (z : Circle) : ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linear_combination h

/-- The point `7/8 + (√15/8) i` of the unit circle, at distance `1/2` from `1`. -/
noncomputable def circleHalfAway : Circle :=
  circlePoint (7 / 8) (Real.sqrt 15 / 8) (by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    linear_combination (1 / 64 : ℝ) * h)

theorem re_circleHalfAway : (circleHalfAway : ℂ).re = 7 / 8 :=
  rfl

/-- The point `31/32 + (3√7/32) i` of the unit circle, at distance `1/4` from `1`. -/
noncomputable def circleQuarterAway : Circle :=
  circlePoint (31 / 32) (3 * Real.sqrt 7 / 32) (by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    linear_combination (9 / 1024 : ℝ) * h)

theorem re_circleQuarterAway : (circleQuarterAway : ℂ).re = 31 / 32 :=
  rfl

/-- The real part of `-1 = exp (π i)` on the unit circle. -/
theorem re_exp_pi : (Circle.exp Real.pi : ℂ).re = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

end InstantonFloer
