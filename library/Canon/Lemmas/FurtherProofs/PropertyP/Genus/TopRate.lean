/-
The largest rate of a neck which contains several ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetForm
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RateSums

/-!
# The largest rates of necks of higher genus

A neck of higher genus behaves like several necks of genus two.  The largest rates are sums of equal
rates of these.

## Main results

* `FurtherProofs.PropertyP.exists_mem_rateSet`
-/

open Finset Function Polynomial

noncomputable section

namespace FurtherProofs.PropertyP

/-- The largest sums of numbers of bounded norm. -/
theorem sum_eq_of_norm_eq {k : ℕ} {a : Fin k → ℂ} {α : ℝ} (hα : 0 < α) (ha : ∀ i, ‖a i‖ ≤ α)
    (h : ‖∑ i, a i‖ = α * k) (i : Fin k) : ∑ i, a i = k * a i := by
  have h1 := add_sum_erase univ a (mem_univ i)
  have h2 : ‖∑ j ∈ univ.erase i, a j‖ ≤ α * k - α := by
    refine (norm_sum_le_of_le _ fun j _ => ha j).trans_eq ?_
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pred i.pos]
    ring
  rw [← h1] at h ⊢
  have h3 := norm_add_le (a i) (∑ j ∈ univ.erase i, a j)
  have h4 : ‖a i‖ = α := le_antisymm (ha i) (by linarith)
  have h5 : ‖∑ j ∈ univ.erase i, a j‖ = α * k - α := le_antisymm h2 (by linarith)
  have h6 := (sameRay_iff_norm_add.2 (by linarith)).norm_smul_eq
  rw [h4, h5, Complex.real_smul, Complex.real_smul] at h6
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hα.ne') ?_
  push_cast at h6
  linear_combination h6

variable {R : ℚ}

/-- The possible rates annihilate the insertions in a neck of genus two. -/
theorem prod_mem_formIdeal (hR : R ≠ 0) {T : Type*} {φ : MvPolynomial T ℂ →ₗ[ℂ] ℂ} {t : T}
    (h : ∃ c : ℚ, |c| = R ∧
      MvPolynomial.X t ^ 5 - MvPolynomial.C (c : ℂ) * MvPolynomial.X t ∈ formIdeal φ) :
    ∏ x ∈ rateSet R, (MvPolynomial.X t - MvPolynomial.C x) ∈ formIdeal φ := by
  obtain ⟨c, hc, h1⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hR (by rw [← hc, abs_zero])
  have h2 := aeval_eq_of_pow_five (Rat.cast_ne_zero.2 hc0) (mk_X_pow_five h1)
    (P := ∏ x ∈ rateSet R, (X - C x)) (Q := 0) fun z hz => by
      rw [eval_prod, eval_zero]
      refine prod_eq_zero (i := z) (mem_rateSet.2 (or_iff_not_imp_left.2 fun hz0 => ?_)) (by simp)
      have h3 : z ^ 4 = c := mul_right_cancel₀ hz0 (by rw [← hz]; ring)
      have h4 : (c : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
        rw [← hc]
        exact_mod_cast (sq_abs c).symm
      rw [← h4, ← h3]
      ring
  rw [map_zero, aeval_algHom_apply] at h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.1 h2
  simpa using h3

/-- **The largest rate of a neck** which contains `k` necks of genus two belongs to the same rate
for all of these. -/
theorem exists_mem_rateSet (hR : R ≠ 0) {k : ℕ} [NeZero k] {r : ℂ} (hr : r ∈ rateSums R (2 * k))
    (hr' : ‖r‖ = topRate R * k) : ∃ ρ ∈ rateSet R, ρ ≠ 0 ∧
      ∀ ⦃J : Type⦄ [Fintype J] (φ : MvPolynomial (J × Fin k) ℂ →ₗ[ℂ] ℂ),
        (∀ t, ∏ x ∈ rateSet R, (MvPolynomial.X t - MvPolynomial.C x) ∈ formIdeal φ) →
        φ (MvPolynomial.aeval (fun j => ∑ s, (MvPolynomial.X (j, s) : MvPolynomial (J × Fin k) ℂ))
          (∏ j, aeval (MvPolynomial.X (R := ℂ) j) (Lagrange.basis (rateSums R (2 * k)) id r))) =
        φ (∏ t, aeval (MvPolynomial.X (R := ℂ) t) (Lagrange.basis (rateSet R) id ρ)) := by
  have hα := topRate_pos hR
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have h1 (s : Fin k → ℂ) (hs : ∀ i, s i ∈ rateSet R) (hsr : ∑ i, s i = r) (i : Fin k) :
      s i = r / k := by
    rw [eq_div_iff hk0, mul_comm, ← hsr]
    exact (sum_eq_of_norm_eq hα (fun i => norm_le_topRate (hs i)) (hsr ▸ hr') i).symm
  obtain ⟨s, hs, hsr⟩ := mem_rateSums.1 hr
  have hρ : r / k ∈ rateSet R := h1 s hs hsr 0 ▸ hs 0
  refine ⟨r / k, hρ, ?_, fun J _ φ hφ => map_eq_of_eval_eq (fun _ => ⟨_, hρ⟩) φ
    (fun t p => hφ t p) fun x hx => ?_⟩
  · rw [← norm_pos_iff, norm_div, hr', Complex.norm_natCast, mul_div_assoc,
      div_self (Nat.cast_ne_zero.2 (NeZero.ne k)), mul_one]
    exact hα
  · have h2 (p : MvPolynomial (J × Fin k) ℂ) (q : ℂ[X]) :
        MvPolynomial.eval x (aeval p q) = eval (MvPolynomial.eval x p) q := by
      rw [← MvPolynomial.coe_aeval_eq_eval]
      exact (aeval_algHom_apply (MvPolynomial.aeval x) p q).symm
    simp only [map_prod, ← aeval_algHom_apply, MvPolynomial.aeval_X, h2, map_sum,
      MvPolynomial.eval_X]
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    by_cases h3 : ∀ s, x (j, s) = r / k
    · have h4 : ∑ s, x (j, s) = r := by simp [h3, mul_div_cancel₀ r hk0]
      rw [h4]
      refine (Lagrange.eval_basis_self (v := id) injective_id.injOn hr).trans
        (prod_eq_one fun s _ => ?_).symm
      rw [h3]
      exact Lagrange.eval_basis_self (v := id) injective_id.injOn hρ
    · push Not at h3
      obtain ⟨s, h3⟩ := h3
      rw [prod_eq_zero (mem_univ s) (Lagrange.eval_basis_of_ne (v := id) h3.symm (hx _))]
      exact Lagrange.eval_basis_of_ne (v := id) (fun h4 => h3 (h1 _ (fun s => hx _) h4.symm s))
        (mem_rateSums.2 ⟨_, fun s => hx _, rfl⟩)

end FurtherProofs.PropertyP
