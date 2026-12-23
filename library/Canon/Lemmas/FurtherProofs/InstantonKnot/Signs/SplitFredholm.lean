/-
Operators which split into Fredholm operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined

/-!
# Operators which split are Fredholm operators

An operator on a manifold with a long neck is glued from operators on the halves.  If these are
invertible up to limits of operators of finite rank, the glued operator is a Fredholm operator.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsSplit.isFredholm`: the theorem.
* `FurtherProofs.InstantonKnot.isFredholm_of_isSplit`: the same for operators which split in the
  limit.
* `FurtherProofs.InstantonKnot.isOperatorClass_of_isFredholm`: comparable Fredholm operators.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : Pieces E F E' F'} {T : E →L[ℝ] F} {S R : E' →L[ℝ] F'} {c ε : ℝ}

namespace Pieces.IsSplit

/-- An operator near the identity is invertible. -/
private theorem isInvertible_of_norm_sub_le [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ x, ‖A x - x‖ ≤ 1 / 2 * ‖x‖) : A.IsInvertible := by
  refine isInvertible_of_norm_sub_lt (S := .id ℝ E) ⟨.refl ℝ E, rfl⟩ (c := 1)
    (fun x => (one_mul _).le) ?_
  exact (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hA).trans_lt (by norm_num)

/-- **An operator which splits** into operators which are invertible up to limits of operators of
finite rank is a Fredholm operator. -/
theorem isFredholm [CompleteSpace E] [CompleteSpace F] [CompleteSpace F']
    (h : P.IsSplit T (S + R) ε) (hP : P.IsBoundedBy c) (hS : S.IsInvertible) (hc : 0 ≤ c)
    (hSc : ∀ w, ‖S.inverse w‖ ≤ c * ‖w‖) (hR : R ∈ approximable E' F') (hε : 0 ≤ ε)
    (hsmall : 2 * c ^ 2 * ε ≤ 1) : IsFredholm T := by
  set Q : F →L[ℝ] E := P.glue ∘L S.inverse ∘L P.cutF
  set K₁ : F →L[ℝ] F := P.glueF ∘L R ∘L S.inverse ∘L P.cutF
  set K₂ : E →L[ℝ] E := P.glue ∘L S.inverse ∘L R ∘L P.cut
  have hR' := isCompactOperator_of_mem_approximable hR
  have h1 : (T ∘L Q - K₁).IsInvertible := isInvertible_of_norm_sub_le fun w => by
    have h2 := h.comm_glue (S.inverse (P.cutF w))
    rw [add_apply, hS.self_apply_inverse, map_add, P.glueF_cutF] at h2
    have h3 : (T ∘L Q - K₁) w - w =
        T (P.glue (S.inverse (P.cutF w))) - (w + P.glueF (R (S.inverse (P.cutF w)))) := by
      simp only [Q, K₁, sub_apply, ContinuousLinearMap.comp_apply]
      abel
    have h4 := (hSc (P.cutF w)).trans (mul_le_mul_of_nonneg_left (hP.norm_cutF w) hc)
    rw [h3]
    refine h2.trans ((mul_le_mul_of_nonneg_left h4 hε).trans ?_)
    nlinarith [norm_nonneg w]
  have h2 : (Q ∘L T - K₂).IsInvertible := isInvertible_of_norm_sub_le fun u => by
    have h3 : (Q ∘L T - K₂) u - u = -P.glue (S.inverse ((S + R) (P.cut u) - P.cutF (T u))) := by
      rw [add_apply, map_sub, map_add, hS.inverse_apply_self, map_sub, map_add, P.glue_cut]
      simp only [Q, K₂, sub_apply, ContinuousLinearMap.comp_apply]
      abel
    have h4 := (hP.norm_glue _).trans (mul_le_mul_of_nonneg_left ((hSc _).trans
      (mul_le_mul_of_nonneg_left (h.comm_cut u) hc)) hc)
    rw [h3, norm_neg]
    refine h4.trans ?_
    nlinarith [norm_nonneg u]
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  refine FloerAnalysis.isFredholm_of_inverse_mod_compact (R := (B.symm : E →L[ℝ] E) ∘L Q)
    (R' := Q ∘L (A.symm : F →L[ℝ] F)) ?_ ?_
  · have h3 : ((B.symm : E →L[ℝ] E) ∘L Q) ∘L T - .id ℝ E = (B.symm : E →L[ℝ] E) ∘L K₂ := by
      ext u
      have h4 : B u = Q (T u) - K₂ u := DFunLike.congr_fun hB u
      refine B.injective ?_
      simp [h4]
    have h4 : IsCompactOperator K₂ := (hR'.comp_clm P.cut).clm_comp (P.glue ∘L S.inverse)
    rw [h3]
    exact h4.clm_comp (B.symm : E →L[ℝ] E)
  · have h3 : T ∘L Q ∘L (A.symm : F →L[ℝ] F) - .id ℝ F = K₁ ∘L (A.symm : F →L[ℝ] F) := by
      ext w
      have h4 : A (A.symm w) = T (Q (A.symm w)) - K₁ (A.symm w) := DFunLike.congr_fun hA _
      rw [A.apply_symm_apply] at h4
      exact sub_eq_iff_eq_add'.2 (eq_sub_iff_add_eq.1 h4).symm
    have h4 : IsCompactOperator K₁ := (hR'.comp_clm (S.inverse ∘L P.cutF)).clm_comp P.glueF
    rw [h3]
    exact h4.comp_clm (A.symm : F →L[ℝ] F)

end Pieces.IsSplit

/-- **An operator which splits in the limit** into operators which are comparable with an invertible
one is a Fredholm operator. -/
theorem isFredholm_of_isSplit [CompleteSpace E] [CompleteSpace F] [CompleteSpace F'] {ι : Type*}
    {l : Filter ι} [l.NeBot] {P : ι → Pieces E F E' F'} (hP : ∃ c, ∀ᶠ i in l, (P i).IsBoundedBy c)
    (hS : S.IsInvertible)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∃ S', S' - S ∈ approximable E' F' ∧ (P i).IsSplit T S' ε) :
    IsFredholm T := by
  obtain ⟨c, hc⟩ := hP
  have h0 : 1 ≤ max (max 1 c) ‖S.inverse‖ := (le_max_left _ _).trans (le_max_left _ _)
  generalize hk : max (max 1 c) ‖S.inverse‖ = k at h0
  obtain ⟨i, hi, S', hS', h1⟩ := (hc.and (h (1 / (2 * k ^ 2)) (by positivity))).exists
  rw [← add_sub_cancel S S'] at h1
  refine h1.isFredholm (c := k) ?_ hS (zero_le_one.trans h0) (fun w => ?_) hS' (by positivity)
    (mul_one_div_cancel (by positivity)).le
  · exact hi.mono (hk ▸ (le_max_right _ _).trans (le_max_left _ _))
  · exact ContinuousLinearMap.le_of_opNorm_le _ (hk ▸ le_max_right _ _) w

/-- Operators which differ from a Fredholm operator by limits of operators of finite rank. -/
theorem isOperatorClass_of_isFredholm [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
    (h : ∀ {T T'}, T ∈ 𝒟 → T' ∈ 𝒟 → T' - T ∈ approximable E F) (hT : T ∈ 𝒟) (hF : IsFredholm T) :
    IsOperatorClass 𝒟 := by
  obtain ⟨p, q, S, hS, i⟩ := exists_corner_eq hF
  exact ⟨h, p, q, S, hS ▸ hT, i⟩

end FurtherProofs.InstantonKnot
