/-
Operators with conditions which almost split into two pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Conditions on pieces

Let an operator almost split into two pieces.  Conditions on the pieces which do not see the part
that is cut off are conditions for the operator.  If both pieces with their conditions are
invertible, so is the operator with all conditions, and its inverse is nearly glued from those of
the pieces.

## Main results

* `FurtherProofs.PropertyP.IsPiece.border_left`, `FurtherProofs.PropertyP.IsPiece.border_right`:
  pieces with conditions.
* `FurtherProofs.PropertyP.exists_equiv_border_of_pieces`: the inverse.
-/

namespace FurtherProofs.PropertyP

variable {E F E₁ F₁ E₂ F₂ V₁ W₁ V₂ W₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {D : E →L[ℝ] F} {D₁ : E₁ →L[ℝ] F₁} {D₂ : E₂ →L[ℝ] F₂}
  {cut₁ : E →L[ℝ] E₁} {cutF₁ : F →L[ℝ] F₁} {glue₁ : E₁ →L[ℝ] E} {glueF₁ : F₁ →L[ℝ] F}
  {cut₂ : E →L[ℝ] E₂} {cutF₂ : F →L[ℝ] F₂} {glue₂ : E₂ →L[ℝ] E} {glueF₂ : F₂ →L[ℝ] F}
  {l₁ : E₁ →L[ℝ] V₁} {m₁ : W₁ →L[ℝ] V₁} {l₂ : E₂ →L[ℝ] V₂} {m₂ : W₂ →L[ℝ] V₂} {ε c : ℝ}

/-- The first piece with its conditions. -/
theorem IsPiece.border_left (h : IsPiece D D₁ cut₁ cutF₁ glue₁ glueF₁ ε) (hε : 0 ≤ ε)
    (h₁ : ∀ x, l₁ (cut₁ (glue₁ x)) = l₁ x) (h₂ : ∀ x, l₂ (cut₂ (glue₁ x)) = 0) :
    IsPiece (border D ((l₁ ∘L cut₁).prod (l₂ ∘L cut₂)) (m₁.prodMap m₂)) (border D₁ l₁ m₁)
      (cut₁.prodMap (.fst ℝ W₁ W₂)) (cutF₁.prodMap (.fst ℝ V₁ V₂))
      (glue₁.prodMap (.inl ℝ W₁ W₂)) (glueF₁.prodMap (.inl ℝ V₁ V₂)) ε where
  norm_glue v := by
    refine norm_prod_le_iff.2 ⟨(h.norm_glue v.1).trans (by gcongr; exact norm_fst_le v),
      norm_prod_le_iff.2 ⟨(norm_snd_le v).trans (by linarith [norm_nonneg v]), ?_⟩⟩
    exact norm_zero.trans_le (by positivity)
  norm_cutF w := norm_prod_le_iff.2
    ⟨(h.norm_cutF w.1).trans (norm_fst_le w), (norm_fst_le w.2).trans (norm_snd_le w)⟩
  norm_glueF w := norm_prod_le_iff.2 ⟨(h.norm_glueF w.1).trans (norm_fst_le w),
    norm_prod_le_iff.2 ⟨norm_snd_le w, norm_zero.trans_le (norm_nonneg w)⟩⟩
  comm_cut u := by
    refine norm_prod_le_iff.2 ⟨(h.comm_cut u.1).trans (by gcongr; exact norm_fst_le u), ?_⟩
    refine (congrArg norm (sub_self (l₁ (cut₁ u.1) + m₁ u.2.1))).trans_le ?_
    exact norm_zero.trans_le (by positivity)
  comm_glue v := by
    refine norm_prod_le_iff.2 ⟨(h.comm_glue v.1).trans (by gcongr; exact norm_fst_le v), ?_⟩
    have h3 : ((l₁ (cut₁ (glue₁ v.1)), l₂ (cut₂ (glue₁ v.1))) + (m₁ v.2, m₂ 0) : V₁ × V₂) -
        (l₁ v.1 + m₁ v.2, 0) = 0 := by
      simp [h₁, h₂]
    exact (congrArg norm h3).trans_le (norm_zero.trans_le (by positivity))

/-- The second piece with its conditions. -/
theorem IsPiece.border_right (h : IsPiece D D₂ cut₂ cutF₂ glue₂ glueF₂ ε) (hε : 0 ≤ ε)
    (h₁ : ∀ x, l₁ (cut₁ (glue₂ x)) = 0) (h₂ : ∀ x, l₂ (cut₂ (glue₂ x)) = l₂ x) :
    IsPiece (border D ((l₁ ∘L cut₁).prod (l₂ ∘L cut₂)) (m₁.prodMap m₂)) (border D₂ l₂ m₂)
      (cut₂.prodMap (.snd ℝ W₁ W₂)) (cutF₂.prodMap (.snd ℝ V₁ V₂))
      (glue₂.prodMap (.inr ℝ W₁ W₂)) (glueF₂.prodMap (.inr ℝ V₁ V₂)) ε where
  norm_glue v := by
    refine norm_prod_le_iff.2 ⟨(h.norm_glue v.1).trans (by gcongr; exact norm_fst_le v),
      norm_prod_le_iff.2 ⟨?_, (norm_snd_le v).trans (by linarith [norm_nonneg v])⟩⟩
    exact norm_zero.trans_le (by positivity)
  norm_cutF w := norm_prod_le_iff.2
    ⟨(h.norm_cutF w.1).trans (norm_fst_le w), (norm_snd_le w.2).trans (norm_snd_le w)⟩
  norm_glueF w := norm_prod_le_iff.2 ⟨(h.norm_glueF w.1).trans (norm_fst_le w),
    norm_prod_le_iff.2 ⟨norm_zero.trans_le (norm_nonneg w), norm_snd_le w⟩⟩
  comm_cut u := by
    refine norm_prod_le_iff.2 ⟨(h.comm_cut u.1).trans (by gcongr; exact norm_fst_le u), ?_⟩
    refine (congrArg norm (sub_self (l₂ (cut₂ u.1) + m₂ u.2.2))).trans_le ?_
    exact norm_zero.trans_le (by positivity)
  comm_glue v := by
    refine norm_prod_le_iff.2 ⟨(h.comm_glue v.1).trans (by gcongr; exact norm_fst_le v), ?_⟩
    have h3 : ((l₁ (cut₁ (glue₂ v.1)), l₂ (cut₂ (glue₂ v.1))) + (m₁ 0, m₂ v.2) : V₁ × V₂) -
        (0, l₂ v.1 + m₂ v.2) = 0 := by
      simp [h₁, h₂]
    exact (congrArg norm h3).trans_le (norm_zero.trans_le (by positivity))

/-- **An operator in two pieces with conditions** is invertible if both pieces with their conditions
are, and its inverse is nearly glued from those of the pieces. -/
theorem exists_equiv_border_of_pieces [CompleteSpace E] [CompleteSpace F] [CompleteSpace V₁]
    [CompleteSpace W₁] [CompleteSpace V₂] [CompleteSpace W₂]
    (h₁ : IsPiece D D₁ cut₁ cutF₁ glue₁ glueF₁ ε) (h₂ : IsPiece D D₂ cut₂ cutF₂ glue₂ glueF₂ ε)
    (hsum : ∀ u, glue₁ (cut₁ u) + glue₂ (cut₂ u) = u)
    (hsumF : ∀ w, glueF₁ (cutF₁ w) + glueF₂ (cutF₂ w) = w)
    (h₁₁ : ∀ x, l₁ (cut₁ (glue₁ x)) = l₁ x) (h₂₁ : ∀ x, l₂ (cut₂ (glue₁ x)) = 0)
    (h₁₂ : ∀ x, l₁ (cut₁ (glue₂ x)) = 0) (h₂₂ : ∀ x, l₂ (cut₂ (glue₂ x)) = l₂ x)
    {T₁ : (E₁ × W₁) ≃L[ℝ] (F₁ × V₁)} {T₂ : (E₂ × W₂) ≃L[ℝ] (F₂ × V₂)}
    (hT₁ : (T₁ : (E₁ × W₁) →L[ℝ] (F₁ × V₁)) = border D₁ l₁ m₁)
    (hT₂ : (T₂ : (E₂ × W₂) →L[ℝ] (F₂ × V₂)) = border D₂ l₂ m₂) (hε : 0 ≤ ε) (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖T₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖T₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * ε) ≤ 1) :
    ∃ T : (E × (W₁ × W₂)) ≃L[ℝ] (F × (V₁ × V₂)),
      (T : (E × (W₁ × W₂)) →L[ℝ] (F × (V₁ × V₂))) =
        border D ((l₁ ∘L cut₁).prod (l₂ ∘L cut₂)) (m₁.prodMap m₂) ∧
      (∀ w, ‖T.symm w‖ ≤ 8 * c * ‖w‖) ∧ ∀ v : V₁ × V₂, ‖T.symm (0, v) -
        (glue₁ (T₁.symm (0, v.1)).1 + glue₂ (T₂.symm (0, v.2)).1,
          ((T₁.symm (0, v.1)).2, (T₂.symm (0, v.2)).2))‖ ≤ 16 * c ^ 2 * ε * ‖v‖ := by
  have h₁' := h₁.border_left (m₁ := m₁) (m₂ := m₂) hε h₁₁ h₂₁
  have h₂' := h₂.border_right (m₁ := m₁) (m₂ := m₂) hε h₁₂ h₂₂
  rw [← hT₁] at h₁'
  rw [← hT₂] at h₂'
  obtain ⟨T, hT, hTc⟩ := exists_equiv_of_pieces h₁' h₂' (fun u => Prod.ext (hsum u.1) (by simp))
    (fun w => Prod.ext (hsumF w.1) (by simp)) hε hc0 hc₁ hc₂ hsmall
  refine ⟨T, hT, hTc, fun v => ?_⟩
  set z₁ := T₁.symm (0, v.1)
  set z₂ := T₂.symm (0, v.2)
  set g₁ := glue₁.prodMap (.inl ℝ W₁ W₂)
  set g₂ := glue₂.prodMap (.inr ℝ W₁ W₂)
  have h3 : ‖T (g₁ z₁) - (0, (v.1, 0))‖ ≤ ε * ‖z₁‖ := by
    have h4 := h₁'.comm_glue z₁
    rw [ContinuousLinearEquiv.coe_coe, T₁.apply_symm_apply, ← hT] at h4
    simpa using h4
  have h4 : ‖T (g₂ z₂) - (0, (0, v.2))‖ ≤ ε * ‖z₂‖ := by
    have h4 := h₂'.comm_glue z₂
    rw [ContinuousLinearEquiv.coe_coe, T₂.apply_symm_apply, ← hT] at h4
    simpa using h4
  have h5 : T.symm (0, v) - (g₁ z₁ + g₂ z₂) =
      -T.symm ((T (g₁ z₁) - (0, (v.1, 0))) + (T (g₂ z₂) - (0, (0, v.2)))) := by
    have h6 : ((0, (v.1, 0)) + (0, (0, v.2)) : F × (V₁ × V₂)) = (0, v) := by simp
    rw [sub_add_sub_comm, h6, map_sub, map_add, T.symm_apply_apply, T.symm_apply_apply, neg_sub]
  have h6 : ‖z₁‖ ≤ c * ‖v‖ := (hc₁ _).trans (mul_le_mul_of_nonneg_left
    (norm_prod_le_iff.2 ⟨norm_zero.trans_le (norm_nonneg v), norm_fst_le v⟩) hc0)
  have h7 : ‖z₂‖ ≤ c * ‖v‖ := (hc₂ _).trans (mul_le_mul_of_nonneg_left
    (norm_prod_le_iff.2 ⟨norm_zero.trans_le (norm_nonneg v), norm_snd_le v⟩) hc0)
  have h8 : g₁ z₁ + g₂ z₂ = (glue₁ z₁.1 + glue₂ z₂.1, (z₁.2, z₂.2)) :=
    Prod.ext rfl (Prod.ext (add_zero _) (zero_add _))
  calc _ = ‖T.symm (0, v) - (g₁ z₁ + g₂ z₂)‖ := by rw [h8]
    _ ≤ 8 * c * (ε * (c * ‖v‖) + ε * (c * ‖v‖)) := by
        rw [h5, norm_neg]
        refine (hTc _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (h3.trans ?_) (h4.trans ?_))) (by positivity))
        · exact mul_le_mul_of_nonneg_left h6 hε
        · exact mul_le_mul_of_nonneg_left h7 hε
    _ = 16 * c ^ 2 * ε * ‖v‖ := by ring

end FurtherProofs.PropertyP
