/-
Eigenvalues of a sum of commuting operators with the same eigenvalues.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Growth

/-!
# Sums of eigenvalues

The eigenvalues of a sum of `k` commuting operators are sums of `k` eigenvalues.  If the largest
ones of each operator have the same fourth power, so do the largest sums.

## Main definitions

* `FurtherProofs.PropertyP.sumsOf T k`: the sums of `k` numbers of the set `T`.

## Main results

* `FurtherProofs.PropertyP.map_aeval_sum_eq_zero`: the sums annihilate the sum of the operators.
* `FurtherProofs.PropertyP.norm_le_of_mem_sumsOf`: the largest sums.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PropertyP

variable {T : Finset ℂ} {k : ℕ}

/-- The sums of `k` numbers of the set `T`. -/
def sumsOf (T : Finset ℂ) (k : ℕ) : Finset ℂ :=
  (Fintype.piFinset fun _ : Fin k => T).image fun l => ∑ i, l i

/-- **Sums of operators.**  If each of `k` operators is annihilated by the product over the numbers
of `T`, then their sum is annihilated by the product over the sums of `k` of them. -/
theorem map_aeval_sum_eq_zero (hT : T.Nonempty) (φ : MvPolynomial (Fin k) ℂ →ₗ[ℂ] ℂ)
    (hφ : ∀ i p, φ ((∏ l ∈ T, (MvPolynomial.X i - MvPolynomial.C l)) * p) = 0) (p : Polynomial ℂ) :
    φ (Polynomial.aeval (∑ i, MvPolynomial.X i)
      ((∏ l ∈ sumsOf T k, (Polynomial.X - Polynomial.C l)) * p)) = 0 := by
  refine (map_eq_of_eval_eq (fun _ => hT) φ hφ (q := 0) fun x hx => ?_).trans (map_zero φ)
  have hs : ∑ i, x i ∈ sumsOf T k := mem_image.2 ⟨x, Fintype.mem_piFinset.2 hx, rfl⟩
  rw [map_mul, map_prod, map_mul, map_prod, prod_eq_zero hs (by simp), zero_mul, map_zero]

/-- **The largest sums.** -/
theorem norm_le_of_mem_sumsOf {r : ℝ} (hT : ∀ l ∈ T, ‖l‖ ≤ r ∧ (‖l‖ = r → l ^ 4 = r ^ 4)) {l : ℂ}
    (hl : l ∈ sumsOf T k) : ‖l‖ ≤ k * r ∧ (‖l‖ = k * r → l ^ 4 = (k * r) ^ 4) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
  have haT := fun i => hT _ (Fintype.mem_piFinset.1 ha i)
  refine ⟨(norm_sum_le_of_le _ fun i _ => (haT i).1).trans_eq (by simp), fun h => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  set c : ℂ := (∑ i, a i) / k
  have hc : ∑ i, a i = k * c := (mul_div_cancel₀ _ hk0).symm
  have hcr : ‖c‖ = r := by
    rw [norm_div, h, Complex.norm_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')]
  have h1 : ∑ i, ‖a i - c‖ ^ 2 ≤ 0 := by
    have h2 : ∑ i, (a i * conj c).re = k * r ^ 2 := by
      rw [← Complex.re_sum, ← sum_mul, hc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hcr]
      norm_cast
    have h3 : ∑ i, ‖a i‖ ^ 2 ≤ k * r ^ 2 :=
      (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (haT i).1 2).trans_eq (by simp)
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, h2] at h3 ⊢
    rw [Complex.normSq_eq_norm_sq c, hcr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖a i - c‖).1
    (le_antisymm h1 (sum_nonneg fun i _ => sq_nonneg _)) ⟨0, hk⟩ (mem_univ _)
  have h3 : a ⟨0, hk⟩ = c := by simpa [sub_eq_zero] using h2
  rw [hc, mul_pow, mul_pow, ← h3, (haT _).2 (by rw [h3, hcr])]

end FurtherProofs.PropertyP
