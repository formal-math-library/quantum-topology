/-
Invertible operators with conditions and operators near them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# Operators near an invertible operator with conditions

If an operator with conditions is invertible, an operator near it is invertible with the same
conditions, and the inverses are close.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_border_of_near`
-/

namespace FurtherProofs.PropertyP

/-- **Operators with conditions which are close to an isomorphism.** -/
theorem exists_equiv_border_of_near {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {D D' : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {T : (E × W) ≃L[ℝ] F × V}
    (hT : border D l m = T) {c θ : ℝ} (hc : 0 < c) (hTc : ∀ w, ‖T.symm w‖ ≤ c * ‖w‖)
    (hD : ‖D' - D‖ ≤ θ) (hθ : 2 * (c * θ) ≤ 1) :
    ∃ T' : (E × W) ≃L[ℝ] F × V, border D' l m = T' ∧ (∀ w, ‖T'.symm w‖ ≤ 2 * c * ‖w‖) ∧
      ∀ w, ‖T'.symm w - T.symm w‖ ≤ 2 * c ^ 2 * θ * ‖w‖ := by
  have h1 : ∀ x, ‖(border D' l m - border D l m) x‖ ≤ θ * ‖x‖ := fun x => by
    have h2 : (border D' l m - border D l m) x = ((D' - D) x.1, 0) :=
      Prod.ext rfl (sub_self (l x.1 + m x.2))
    rw [h2, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((D' - D).le_of_opNorm_le hD x.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) ((norm_nonneg _).trans hD))
  have h2 : ∀ x, ‖x‖ ≤ c * ‖T x‖ := fun x => by simpa using hTc (T x)
  obtain ⟨T', hT'⟩ := isInvertible_of_norm_sub_lt (S := border D l m) (T := border D' l m)
    ⟨T, hT.symm⟩ (c := c⁻¹) (fun x => (inv_mul_le_iff₀ hc).2 (hT ▸ h2 x))
    ((ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) h1).trans_lt (by
      rw [← one_div, lt_div_iff₀' hc]
      linarith))
  have h3 : ∀ w, ‖T (T'.symm w) - w‖ ≤ θ * ‖T'.symm w‖ := fun w => by
    have h4 := h1 (T'.symm w)
    rw [sub_apply, ← hT', hT] at h4
    rw [← norm_neg, neg_sub]
    simpa using h4
  have h4 : ∀ w, ‖T'.symm w‖ ≤ 2 * c * ‖w‖ := fun w => by
    have h5 := h2 (T'.symm w)
    have h6 := norm_le_norm_add_norm_sub' (T (T'.symm w)) w
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add le_rfl (h3 w))) hc.le
    nlinarith [norm_nonneg (T'.symm w)]
  refine ⟨T', hT'.symm, h4, fun w => ?_⟩
  have h5 := h2 (T'.symm w - T.symm w)
  rw [map_sub, T.apply_symm_apply] at h5
  refine h5.trans ?_
  calc c * ‖T (T'.symm w) - w‖ ≤ c * (θ * (2 * c * ‖w‖)) := by
        gcongr
        exact (h3 w).trans (mul_le_mul_of_nonneg_left (h4 w) ((norm_nonneg _).trans hD))
    _ = _ := by ring

end FurtherProofs.PropertyP
