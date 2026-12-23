/-
The power series with `exp (Λ) * sinh (t / 2) / (t / 2) = 1`.
-/
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# The inverse of `sinh (t / 2) / (t / 2)` as an exponential

Over a field `k` of characteristic zero, a power series `Λ` without constant term whose
exponential is the inverse of `sinh (t / 2) / (t / 2)` is minus twice the generating series of
the modified Bernoulli numbers.

* `PowerSeries.coeff_exp_subst`: the coefficients of the exponential of a power series without
  constant term, as finite sums.
* `PowerSeries.coeff_map_sinhHalfDivHalf`: the coefficients of `sinh (t / 2) / (t / 2)`.
* `PowerSeries.coeff_eq_of_exp_subst_mul_sinhHalfDivHalf`: the characterization.
-/

namespace PowerSeries

/-- Applying a ring homomorphism to the coefficients commutes with the derivative. -/
theorem map_derivative {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : R⟦X⟧) : map φ (d⁄dX R f) = d⁄dX S (map φ f) := by
  ext n
  simp [coeff_derivative]

variable {k : Type*} [Field k] [CharZero k]

/-- The coefficient of `tʳ` in the exponential of a power series `Λ` without constant term is
the sum of the coefficients of `tʳ` in `Λᵐ / m!` over `m ≤ r`. -/
theorem coeff_exp_subst {Λ : k⟦X⟧} (hΛ : constantCoeff Λ = 0) (r : ℕ) :
    coeff r ((exp k).subst Λ) =
      ∑ m ∈ Finset.Iic r, ((m.factorial : k))⁻¹ * coeff r (Λ ^ m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hΛ),
    finsum_eq_sum_of_support_subset (s := Finset.Iic r)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_exp, smul_eq_mul, one_div, map_inv₀, map_natCast]
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.coe_Iic, Set.mem_Iic]
    by_contra hc
    apply hm
    obtain ⟨c, hc'⟩ := X_dvd_iff.mpr hΛ
    rw [hc', mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

/-- The coefficient of `tⁱ` in `sinh (t / 2) / (t / 2)`, over a field of characteristic zero:
`((1/2)ⁱ⁺¹ - (-1/2)ⁱ⁺¹) / (i + 1)!`. -/
theorem coeff_map_sinhHalfDivHalf (i : ℕ) :
    coeff i (map (algebraMap ℚ k) sinhHalfDivHalf) =
      ((1 / 2 : k) ^ (i + 1) - (1 / 2 - 1 : k) ^ (i + 1)) / ((i + 1).factorial : k) := by
  rw [coeff_map, sinhHalfDivHalf, coeff_mk, map_sub, coeff_rescale, coeff_rescale, coeff_exp]
  have h : (1 / 2 - 1 : k) = -(1 / 2) := by ring
  rw [h]
  simp only [Algebra.algebraMap_self, map_sub, map_mul, map_pow, map_neg, map_div₀, map_one,
    map_ofNat, map_natCast]
  ring

/-- A power series `Λ` without constant term whose exponential is the inverse of
`sinh (t / 2) / (t / 2)` is minus twice the generating series of the modified Bernoulli
numbers. -/
theorem coeff_eq_of_exp_subst_mul_sinhHalfDivHalf {Λ : k⟦X⟧} (hΛ : constantCoeff Λ = 0)
    (h : (exp k).subst Λ * map (algebraMap ℚ k) sinhHalfDivHalf = 1) (n : ℕ) :
    coeff n Λ = -2 * (modifiedBernoulli n : k) := by
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, hΛ, modifiedBernoulli_zero, Rat.cast_zero, mul_zero]
  | succ n =>
    set φ := (exp k).subst Λ with hφ
    set S' := map (algebraMap ℚ k) sinhHalfDivHalf with hS'
    set B' := map (algebraMap ℚ k) ((2 : ℚ) • PowerSeries.mk modifiedBernoulli) with hB'
    -- the derivative of the exponential
    have dφ : d⁄dX k φ = φ * d⁄dX k Λ := by
      rw [hφ, derivative_subst (HasSubst.of_constantCoeff_zero' hΛ), derivative_exp]
    -- the logarithmic derivative of `sinh (t / 2) / (t / 2)`, over `k`
    have dS : S' * d⁄dX k B' = d⁄dX k S' := by
      have hℚ := mul_derivative_logOf constantCoeff_sinhHalfDivHalf
      rw [← two_smul_mk_modifiedBernoulli] at hℚ
      have := congrArg (map (algebraMap ℚ k)) hℚ
      rwa [map_mul, map_derivative, map_derivative] at this
    -- differentiate the hypothesis
    have key : d⁄dX k Λ + d⁄dX k B' = 0 := by
      have h0 := congrArg (d⁄dX k) h
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, dφ, ← dS, smul_eq_mul, smul_eq_mul]
        at h0
      calc d⁄dX k Λ + d⁄dX k B' = (φ * S') * (d⁄dX k Λ + d⁄dX k B') := by rw [h, one_mul]
        _ = 0 := by linear_combination h0
    have hc := congrArg (coeff n) key
    rw [map_add, coeff_derivative, coeff_derivative, hB', coeff_map, coeff_smul, coeff_mk,
      map_zero] at hc
    have hn : ((n : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hc' : (coeff (n + 1) Λ + 2 * (modifiedBernoulli (n + 1) : k)) * ((n : k) + 1) = 0 := by
      rw [← hc]
      simp only [smul_eq_mul, map_mul, eq_ratCast, Rat.cast_ofNat]
      ring
    rcases mul_eq_zero.mp hc' with h1 | h1
    · linear_combination h1
    · exact absurd h1 hn

end PowerSeries
