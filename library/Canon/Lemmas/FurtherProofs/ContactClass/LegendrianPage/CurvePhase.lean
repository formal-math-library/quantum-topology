/-
Phases along Legendrian curves.
-/
import Canon.Lemmas.ContactOpenBook.Section

/-!
# Phases along Legendrian curves

The phase at a point of a contact submanifold is a primitive of the one-form to second order.  Along
a Legendrian curve through the point it vanishes to third order.

## Main results

* `FurtherProofs.ContactClass.exists_abs_phase_le`: the bound.
-/

open scoped ContDiff
open Set ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- **Phases along a Legendrian curve** vanish to third order. -/
theorem exists_abs_phase_le (hB : A.Bounds C δ) {c : ℝ → Space N} (hc : ContDiff ℝ ∞ c)
    (hcA : ∀ u, c u ∈ A.carrier) (hleg : ∀ u ∈ Icc (0 : ℝ) 1, A.a (c u) (deriv c u) = 0) :
    ∃ D r : ℝ, 0 ≤ D ∧ 0 < r ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |v - u| ≤ r →
      |A.phase (c u) (c v)| ≤ D * |v - u| ^ 3 := by
  obtain ⟨K, r, hK, hr, -, htay⟩ := exists_taylor isOpen_univ
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (subset_univ _) hc.contDiffOn
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by simp)).continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, zero_le_one⟩)
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hB.one_le
  have hδ := hB.pos
  have hcd : ∀ v, HasDerivAt c (deriv c v) v := fun v => (hc.differentiable (by simp) v).hasDerivAt
  refine ⟨C * K ^ 2 * L + C * L * K, min r (δ / (K + 1)), by positivity, by positivity,
    fun u hu v hv huv => ?_⟩
  obtain ⟨huvr, huvδ⟩ := le_min_iff.1 huv
  have hphase : ∀ t, HasDerivAt (fun t => A.phase (c u) (c t))
      (A.phaseDeriv (c u) (c t) (deriv c t)) t := fun t =>
    (A.hasFDerivAt_phase (c u) (c t)).comp_hasDerivAt t (hcd t)
  have hseg : ∀ t ∈ uIcc u v, t ∈ Icc (0 : ℝ) 1 ∧ |t - u| ≤ |v - u| := fun t ht =>
    ⟨uIcc_subset_Icc hu hv ht, abs_sub_left_of_mem_uIcc ht⟩
  have hbound : ∀ t ∈ uIcc u v, ‖A.phaseDeriv (c u) (c t) (deriv c t)‖ ≤
      (C * K ^ 2 * L + C * L * K) * |v - u| ^ 2 := fun t ht => by
    obtain ⟨htI, htu⟩ := hseg t ht
    set e := deriv c t with he
    set h := c t - c u with hh
    set s := t - u with hs
    have hsr : ‖s‖ ≤ r := htu.trans huvr
    have h1 : ‖h‖ ≤ K * |s| := (htay u hu t hsr).2.1
    have h2 : ‖h - s • e‖ ≤ K * |s| ^ 2 := by
      have h3 := (htay t htI u (by rwa [norm_sub_rev])).2.2
      rw [show ‖u - t‖ = |s| by rw [norm_sub_rev, Real.norm_eq_abs], ← norm_neg] at h3
      refine le_of_eq_of_le (congrArg norm ?_) h3
      rw [(hcd t).hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, hh, hs, he]
      module
    have h3 : ‖h‖ ≤ δ := by
      refine h1.trans ((mul_le_mul_of_nonneg_left (htu.trans huvδ) hK).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h4 := hB.a_taylor (c u) (hcA u) (c t) h3
    have h5 := hL t htI
    rw [← he] at h5
    have h6 := hB.fderiv_a_le (c u) (hcA u)
    have hsplit : A.phaseDeriv (c u) (c t) e =
        -((A.a (c t) - A.a (c u) - fderiv ℝ A.a (c u) h) e) +
          (fderiv ℝ A.a (c u) e (h - s • e) - fderiv ℝ A.a (c u) (h - s • e) e) / 2 := by
      have h7 := hleg t htI
      rw [← he] at h7
      simp only [phaseDeriv, add_apply, smul_apply, ContinuousLinearMap.flip_apply, sub_apply,
        map_sub, map_smul, smul_eq_mul, h7, ← hh]
      ring
    have h7 : ‖fderiv ℝ A.a (c u) e (h - s • e)‖ ≤ C * L * (K * |s| ^ 2) :=
      ((fderiv ℝ A.a (c u)).le_of_opNorm₂_le_of_le h6 h5 h2)
    have h8 : ‖fderiv ℝ A.a (c u) (h - s • e) e‖ ≤ C * (K * |s| ^ 2) * L :=
      ((fderiv ℝ A.a (c u)).le_of_opNorm₂_le_of_le h6 h2 h5)
    have h9 : ‖(A.a (c t) - A.a (c u) - fderiv ℝ A.a (c u) h) e‖ ≤ C * (K * |s|) ^ 2 * L :=
      ContinuousLinearMap.le_of_opNorm_le_of_le _
        (h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hC0)) h5
    have h10 : |s| ^ 2 ≤ |v - u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htu 2
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_div, Real.norm_two]
    have h11 := norm_sub_le (fderiv ℝ A.a (c u) e (h - s • e)) (fderiv ℝ A.a (c u) (h - s • e) e)
    have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ C * K ^ 2 * L + C * L * K by positivity)
    linarith
  have hmv := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hphase t).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  have h0 : A.phase (c u) (c u) = 0 := by simp [phase]
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

end FurtherProofs.ContactClass
