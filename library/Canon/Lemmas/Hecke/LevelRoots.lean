import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The roots of `q = e^{2πi/(K+N)}` used for the Hecke algebra at a root of unity

For natural numbers `N` and `K` the Hecke algebra at the root of unity `q = e^{2πi/(K+N)}` is
written with the roots `q^{1/2N} = e^{2πi/(2N(K+N))}` and `q^{1/2} = e^{2πi/(2(K+N))}`.  This file
proves the relations between the three numbers.
-/

namespace Hecke

open Complex

open scoped Real

/-- The root `e^{2πi/(2(K+N))}` is the `N`-th power of the root `e^{2πi/(2N(K+N))}`. -/
theorem exp_levelRoot_pow (N K : ℕ) (hN : N ≠ 0) :
    exp (2 * π * I / (2 * N * (K + N))) ^ N = exp (2 * π * I / (2 * (K + N))) := by
  rw [← exp_nat_mul]
  congr 1
  have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h2 : (K : ℂ) + N ≠ 0 := by
    have : K + N ≠ 0 := by omega
    exact_mod_cast this
  field_simp

/-- The square of the root `e^{2πi/(2(K+N))}` is `e^{2πi/(K+N)}`. -/
theorem exp_levelRoot_sq (N K : ℕ) :
    exp (2 * π * I / (2 * (K + N))) ^ 2 = exp (2 * π * I / (K + N)) := by
  rw [← exp_nat_mul]
  congr 1
  by_cases h : (K : ℂ) + N = 0
  · simp [h]
  · push_cast
    field_simp

/-- The `2N`-th power of the root `e^{2πi/(2N(K+N))}` is `e^{2πi/(K+N)}`. -/
theorem exp_levelRoot_pow_two_mul (N K : ℕ) (hN : N ≠ 0) :
    exp (2 * π * I / (2 * N * (K + N))) ^ (2 * N) = exp (2 * π * I / (K + N)) := by
  rw [mul_comm 2 N, pow_mul, exp_levelRoot_pow N K hN, exp_levelRoot_sq]

/-- The number `e^{2πi/(K+N)}` is a primitive root of unity of order `K + N`. -/
theorem isPrimitiveRoot_exp_level (N K : ℕ) (h : K + N ≠ 0) :
    IsPrimitiveRoot (exp (2 * π * I / (K + N))) (K + N) := by
  have := isPrimitiveRoot_exp (K + N) h
  rwa [Nat.cast_add] at this

/-- The value `e^{2πi/z}` for `z = 4` is `i`. -/
theorem exp_two_pi_mul_I_div_of_eq_four (z : ℂ) (hz : z = 4) : exp (2 * π * I / z) = I := by
  rw [hz, show (2 * π * I / 4 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The value `e^{2πi/z}` for `z = 2` is `-1`. -/
theorem exp_two_pi_mul_I_div_of_eq_two (z : ℂ) (hz : z = 2) : exp (2 * π * I / z) = -1 := by
  rw [hz, show (2 * π * I / 2 : ℂ) = π * I by ring, exp_pi_mul_I]

/-- The value `e^{2πi/z}` for `z = 0`, where the quotient is `0`, is `1`. -/
theorem exp_two_pi_mul_I_div_of_eq_zero (z : ℂ) (hz : z = 0) : exp (2 * π * I / z) = 1 := by
  rw [hz, div_zero, exp_zero]

/-- The value `e^{2πi/z}` for a positive natural number `z = m` is a primitive root of unity of
order `m`. -/
theorem isPrimitiveRoot_exp_of_eq (z : ℂ) (m : ℕ) (hm : m ≠ 0) (hz : z = m) :
    IsPrimitiveRoot (exp (2 * π * I / z)) m := by
  rw [hz]
  exact isPrimitiveRoot_exp m hm

end Hecke
