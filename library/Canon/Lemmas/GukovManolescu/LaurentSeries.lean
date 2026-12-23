/-
Series with Laurent polynomials in `q` as coefficients.
-/
import Canon.Lemmas.GukovManolescu.FiniteSeries
import Canon.Lemmas.HomogeneousBraid.HalfVariable

/-!
# Two-variable series with Laurent polynomial coefficients

For integer Laurent polynomials `f k` in `q`, odd in `k` and zero for even `k`, the series
`½ ∑ f m (x ^ (m / 2) - x ^ (-m / 2))` has the balanced expansion as its asymptotic expansion if
the expansions of the `f k` are differences of the coefficients at `0`, and an operator kills it
if it kills `∑ f k z ^ k`.

* `GukovManolescu.antisymmetrization_halfPowerSeries`: the series.
* `GukovManolescu.hasExpExpansion_antisymmetrization`: the boundary value.
* `GukovManolescu.operatorAction_antisymmetrization_eq_zero`: annihilation.

Lemma-level file: no notion of the library is defined here.
-/

open LaurentPolynomial HomogeneousBraid
open scoped LaurentPolynomial

namespace GukovManolescu

variable {f : ℤ → ℤ[T;T⁻¹]}

/-- The series with coefficients `f m` at `x ^ (k / 2)` is `f k / 2`. -/
theorem antisymmetrization_halfPowerSeries (hfneg : ∀ k, f (-k) = -f k)
    (hfeven : ∀ k, Even k → f k = 0) :
    antisymmetrization (fun k => halfPowerSeries (doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f k)))) =
      fun k => halfPowerSeries (C (1 / 2 : ℚ) * doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f k))) := by
  have hhalf : ∀ p : ℚ[T;T⁻¹],
      (1 / 2 : ℚ) • halfPowerSeries p = halfPowerSeries (C (1 / 2 : ℚ) * p) := fun p => by
    rw [map_mul, show halfPowerSeries (C (1 / 2 : ℚ)) = HahnSeries.C (1 / 2 : ℚ) from
      eval₂_C _ _ _, HahnSeries.C_mul_eq_smul]
  funext k
  rw [antisymmetrization_eq_ite]
  split_ifs with hk hk0
  · exact hhalf _
  · rw [hfneg, map_neg, map_neg, map_neg, smul_neg, neg_neg]
    exact hhalf _
  · simp [hfeven k (Int.not_odd_iff_even.1 hk)]

/-- The series has the balanced expansion as its boundary value. -/
theorem hasExpExpansion_antisymmetrization (hfneg : ∀ k, f (-k) = -f k)
    (hfeven : ∀ k, Even k → f k = 0) {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]}
    (hΔ : LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
    (hΔ0 : doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ≠ 0)
    (hP : ∀ r, LaurentPolynomial.invert (P r) = P r)
    (hS : ∀ r, ∃ S : LaurentSeries ℚ,
      S * expandAtZero (doubleExponents
          (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) ^ (2 * r + 1) =
        expandAtZero ((T 1 - T (-1)) * doubleExponents (P r)) ∧
      ∀ k, PowerSeries.coeff r (expSubstB (f k)) = S.coeff k - S.coeff (-k)) (k : ℤ) :
    HasExpExpansion (antisymmetrization (fun k => halfPowerSeries (doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f k)))) k)
      (fun r => boundaryCoeff Δ P r k) := by
  rw [antisymmetrization_halfPowerSeries hfneg hfeven]
  refine cast (congrArg _ (funext fun r => congrArg _ ?_)) (hasExpExpansion_halfPowerSeries _)
  obtain ⟨S, hS1, hS2⟩ := hS r
  rw [boundaryCoeff_eq hΔ hΔ0 (hP r) hS1, ← hS2, map_mul, expandAtExp, eval₂_C, ← expandAtExp,
    PowerSeries.coeff_C_mul, expandAtExp_doubleExponents_map]
  ring

/-- An operator whose monomials kill `∑ f k z ^ k` kills the series. -/
theorem operatorAction_antisymmetrization_eq_zero (hfneg : ∀ k, f (-k) = -f k)
    (hfeven : ∀ k, Even k → f k = 0) (α : Polynomial (Polynomial ℚ[T;T⁻¹]))
    (hrec : ∀ i, ∑ a ∈ operatorSupport α, C (operatorCoeff α a) *
      T (a.2.2 + a.1 * (i - 2 * a.2.1)) * doubleExponents
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f (i - 2 * a.2.1))) = 0) (k : ℤ) :
    operatorAction α (antisymmetrization (fun k => halfPowerSeries (doubleExponents
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f k))))) k = 0 := by
  rw [antisymmetrization_halfPowerSeries hfneg hfeven]
  have h := congrArg (fun p => halfPowerSeries (C (1 / 2 : ℚ) * p)) (hrec k)
  rw [sum_operatorSupport α fun a c => C c * T (a.2.2 + a.1 * (k - 2 * a.2.1)) *
    doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f (k - 2 * a.2.1)))] at h
  simp only [mul_zero, map_zero] at h
  rw [← h, operatorAction, Polynomial.sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmon : ∀ r : ℚ[T;T⁻¹], (r.coeff.sum fun e c => C c * T e) = r := fun r => by
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
        (by intros; rw [map_add, add_mul]), hp, hq]
    | C_mul_T e a =>
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), single_eq_C_mul_T]
  conv_lhs => rw [← hmon ((α.coeff j).coeff i)]
  rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) =
      halfPowerSeries (T ((j : ℤ) * (k - 2 * i))) by
    rw [← one_mul (T _), ← map_one C, halfPowerSeries_C_mul_T]; push_cast; rfl,
    ← map_mul, ← map_mul, T_add]
  congr 1
  ring

end GukovManolescu
