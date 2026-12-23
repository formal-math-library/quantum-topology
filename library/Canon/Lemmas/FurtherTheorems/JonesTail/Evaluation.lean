/-
Rational functions at a power of `q`.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Rational functions at a power of `q`

A power `q ^ a` with `a ≠ 0` is transcendental over the rational numbers, so that rational functions
have a value there, a series in powers of `q`.

## Main definition

* `FurtherTheorems.JonesTail.atPower`: the value at `q ^ a`, as a homomorphism of rings.
-/

open HahnSeries

namespace FurtherTheorems.JonesTail

/-- Natural powers of a power of `q`. -/
theorem single_one_pow (a : ℚ) (n : ℕ) : single a (1 : ℚ) ^ n = single ((n : ℚ) * a) 1 := by
  rw [single_pow, one_pow, nsmul_eq_mul]

/-- Integer powers of a power of `q`. -/
theorem single_one_zpow (a : ℚ) (m : ℤ) : single a (1 : ℚ) ^ m = single ((m : ℚ) * a) 1 := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast, single_one_pow, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, single_one_pow, inv_single, inv_one, Int.cast_neg, Int.cast_natCast,
      neg_mul]

variable {a : ℚ}

/-- The coefficients of a polynomial at `q ^ a`. -/
theorem coeff_eval₂ (ha : a ≠ 0) (p : Polynomial ℚ) (n : ℕ) :
    (p.eval₂ C (single a (1 : ℚ))).coeff (n * a) = p.coeff n := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum, coeff_sum, Finset.sum_eq_single n]
  · rw [single_one_pow, C_apply, single_mul_single, zero_add, mul_one, coeff_single_same]
  · intro m _ hm
    rw [single_one_pow, C_apply, single_mul_single, zero_add, mul_one, coeff_single_of_ne]
    exact fun h => hm (by exact_mod_cast (mul_right_cancel₀ ha h).symm)
  · intro h
    simp [Polynomial.notMem_support_iff.1 h]

/-- The value of rational functions at `q ^ a`, as a homomorphism of rings. -/
noncomputable def atPower (ha : a ≠ 0) : RatFunc ℚ →+* HahnSeries ℚ ℚ :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom C (single a (1 : ℚ))) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h => nonZeroDivisors.ne_zero hp (Polynomial.ext fun n => by
      rw [← coeff_eval₂ ha, Polynomial.coeff_zero]
      exact (congrArg (fun f : HahnSeries ℚ ℚ => f.coeff (n * a)) h).trans coeff_zero)

/-- The homomorphism evaluates a rational function. -/
theorem atPower_apply (ha : a ≠ 0) (f : RatFunc ℚ) : atPower ha f = f.eval C (single a 1) := by
  rw [atPower, RatFunc.liftRingHom_apply]
  rfl

/-- The value of the powers of the variable. -/
theorem atPower_X_zpow (ha : a ≠ 0) (m : ℤ) :
    atPower ha (RatFunc.X ^ m) = single ((m : ℚ) * a) 1 := by
  rw [map_zpow₀, atPower_apply, RatFunc.eval_X, single_one_zpow]

end FurtherTheorems.JonesTail
