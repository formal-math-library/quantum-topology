/-
The surgery series as a product.
-/
import Canon.GukovManolescu.Zhat

/-!
# The surgery series as a product

For a series with finitely many terms, `GukovManolescu.surgerySeries` gives the coefficients of the
product with `x^{1/(2r)} - x^{-1/(2r)}` in the algebra of combinations of powers of `x`.  For an
infinite series every coefficient is that of the products with its large finite parts.

## Main results

* `GukovManolescu.surgerySeries_eq_coeff_mul`.
* `GukovManolescu.eventually_surgerySeries_eq_coeff_mul`.
-/

open AddMonoidAlgebra Filter

namespace GukovManolescu

/-- The coefficients of a combination of the powers `x^{k/2}`. -/
theorem coeff_sum_single (φ : ℤ →₀ HahnSeries ℚ ℚ) (w : ℚ) :
    (φ.sum fun k f => single ((k : ℚ) / 2) f).coeff w = coeffAtExponent φ w := by
  classical
  rw [Finsupp.sum, coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_single, Finsupp.single_apply, coeffAtExponent]
  split_ifs with h
  · have hw : ∀ k : ℤ, (k : ℚ) / 2 = w ↔ k = (2 * w).num := fun k => by
      rw [← @Int.cast_inj ℚ, (Rat.den_eq_one_iff _).1 h, div_eq_iff two_ne_zero, mul_comm w]
    simp only [hw, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
    split_ifs with h0
    exacts [h0.symm, rfl]
  · refine Finset.sum_eq_zero fun k _ => if_neg ?_
    rintro rfl
    exact h (by rw [mul_div_cancel₀ _ (two_ne_zero' ℚ)]; exact Rat.den_intCast k)

/-- **The surgery series is a product.** For a series `F = ∑_k φ_k x^{k/2}` with finitely many terms
the surgery series gives the coefficients of `(x^{1/(2r)} - x^{-1/(2r)}) F`. -/
theorem surgerySeries_eq_coeff_mul (r : ℕ) (φ : ℤ →₀ HahnSeries ℚ ℚ) (u : ℚ) :
    surgerySeries r φ u = ((single (1 / (2 * r) : ℚ) 1 - single (-(1 / (2 * r)) : ℚ) 1) *
      φ.sum fun k f => single ((k : ℚ) / 2) f).coeff u := by
  rw [sub_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, coeff_single_mul_apply,
    one_mul, one_mul, coeff_sum_single, coeff_sum_single, surgerySeries, neg_neg, neg_add_eq_sub,
    add_comm u]

/-- **The surgery series of an infinite series.** Each coefficient is the coefficient of the product
of `x^{1/(2r)} - x^{-1/(2r)}` with every large enough finite part of the series
`F = ∑_k φ_k x^{k/2}`. -/
theorem eventually_surgerySeries_eq_coeff_mul (r : ℕ) (φ : ℤ → HahnSeries ℚ ℚ) (u : ℚ) :
    ∀ᶠ s : Finset ℤ in atTop, surgerySeries r φ u =
      ((single (1 / (2 * r) : ℚ) 1 - single (-(1 / (2 * r)) : ℚ) 1) *
        ∑ k ∈ s, single ((k : ℚ) / 2) (φ k)).coeff u := by
  classical
  refine (eventually_ge_atTop {(2 * (u - 1 / (2 * r))).num, (2 * (u + 1 / (2 * r))).num}).mono
    fun s hs => ?_
  let ψ : ℤ →₀ HahnSeries ℚ ℚ := Finsupp.onFinset s (fun k => if k ∈ s then φ k else 0)
    fun k hk => by_contra fun h => hk (if_neg h)
  have hψ : ∀ k ∈ s, ψ k = φ k := fun k hk => if_pos hk
  have h := surgerySeries_eq_coeff_mul r ψ u
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ fun k _ => by simp,
    Finset.sum_congr rfl fun k hk => by rw [hψ k hk]] at h
  rw [← h, surgerySeries, surgerySeries, coeffAtExponent, coeffAtExponent, coeffAtExponent,
    coeffAtExponent, hψ _ (hs (Finset.mem_insert_self _ _)),
    hψ _ (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))]

end GukovManolescu
