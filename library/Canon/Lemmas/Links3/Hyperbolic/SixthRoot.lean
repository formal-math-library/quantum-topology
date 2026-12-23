/-
The shape parameter of the regular ideal tetrahedron.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The shape parameter of the regular ideal tetrahedron

The number `exp (π i / 3) = (1 + √3 i) / 2` is the solution of `z² = z - 1` in the upper half-plane.
-/

namespace Published3.SixthRoot

/-- The value of `exp (π i / 3)`. -/
theorem exp_eq : Complex.exp (Real.pi / 3 * Complex.I) = 1 / 2 + √3 / 2 * Complex.I := by
  rw [show (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  rfl

/-- The number `exp (π i / 3)` lies in the upper half-plane. -/
theorem im_pos : 0 < (Complex.exp (Real.pi / 3 * Complex.I)).im := by
  rw [exp_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  simp

/-- The number `exp (π i / 3)` is a solution of `z² = z - 1`. -/
theorem sq_eq : Complex.exp (Real.pi / 3 * Complex.I) ^ 2 =
    Complex.exp (Real.pi / 3 * Complex.I) - 1 := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [exp_eq]
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4) * Complex.I_sq

/-- The number `exp (π i / 3)` is a sixth root of unity. -/
theorem pow_six : Complex.exp (Real.pi / 3 * Complex.I) ^ 6 = 1 := by
  rw [← Complex.exp_nat_mul, show ((6 : ℕ) : ℂ) * (Real.pi / 3 * Complex.I) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

end Published3.SixthRoot
