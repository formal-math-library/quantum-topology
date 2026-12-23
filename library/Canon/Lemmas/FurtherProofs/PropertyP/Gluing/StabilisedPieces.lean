/-
Operators in two pieces with further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised

/-!
# Stabilised operators in two pieces

If an operator almost splits into two pieces and if finitely many further unknowns and equations
make the pieces invertible, the same unknowns and equations make the operator invertible.  So the
index of the operator is the sum of those of the pieces.

## Main results

* `FurtherProofs.PropertyP.IsPiece.stabilised`: one piece.
* `FurtherProofs.PropertyP.exists_equiv_stabilised`: two pieces.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F E₁ F₁ E₂ F₂ U W U₁ W₁ U₂ W₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  {T : E →L[ℝ] F} {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}
  {cut : E →L[ℝ] E₁} {cutF : F →L[ℝ] F₁} {glue : E₁ →L[ℝ] E} {glueF : F₁ →L[ℝ] F}
  {B : U →L[ℝ] F} {C : E →L[ℝ] W} {B₁ : U₁ →L[ℝ] F₁} {C₁ : E₁ →L[ℝ] W₁} {ε η : ℝ}

/-- **One piece** with further unknowns and equations. -/
theorem IsPiece.stabilised (h : IsPiece T T₁ cut cutF glue glueF ε)
    {p : U →L[ℝ] U₁} {i : U₁ →L[ℝ] U} {p' : W →L[ℝ] W₁} {i' : W₁ →L[ℝ] W}
    (hi : ∀ u, ‖i u‖ ≤ ‖u‖) (hp' : ∀ w, ‖p' w‖ ≤ ‖w‖) (hi' : ∀ w, ‖i' w‖ ≤ ‖w‖)
    (hB : ∀ u, ‖B₁ (p u) - cutF (B u)‖ ≤ η * ‖u‖) (hB' : ∀ u, ‖B (i u) - glueF (B₁ u)‖ ≤ η * ‖u‖)
    (hC : ∀ x, ‖C₁ (cut x) - p' (C x)‖ ≤ η * ‖x‖) (hC' : ∀ x, ‖C (glue x) - i' (C₁ x)‖ ≤ η * ‖x‖)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsPiece (stabilised T B C) (stabilised T₁ B₁ C₁) (cut.prodMap p) (cutF.prodMap p')
      (glue.prodMap i) (glueF.prodMap i') (ε + η) where
  norm_glue v := max_le ((h.norm_glue v.1).trans (by gcongr; exact norm_fst_le v)) (by
    have := (hi v.2).trans (norm_snd_le v)
    simpa using by linarith [norm_nonneg v])
  norm_cutF w := max_le_max (h.norm_cutF w.1) (hp' w.2)
  norm_glueF w := max_le_max (h.norm_glueF w.1) (hi' w.2)
  comm_cut u := by
    refine max_le ?_ ((hC u.1).trans ?_)
    · refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans
        (add_le_add (h.comm_cut u.1) (hB u.2)) |>.trans ?_)
      · show T₁ (cut u.1) + B₁ (p u.2) - cutF (T u.1 + B u.2) = _
        rw [map_add, add_sub_add_comm]
      · rw [add_mul]
        gcongr
        exacts [norm_fst_le u, norm_snd_le u]
    · gcongr
      exacts [le_add_of_nonneg_left hε, norm_fst_le u]
  comm_glue v := by
    refine max_le ?_ ((hC' v.1).trans ?_)
    · refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans
        (add_le_add (h.comm_glue v.1) (hB' v.2)) |>.trans ?_)
      · show T (glue v.1) + B (i v.2) - glueF (T₁ v.1 + B₁ v.2) = _
        rw [map_add, add_sub_add_comm]
      · rw [add_mul]
        gcongr
        exacts [norm_fst_le v, norm_snd_le v]
    · gcongr
      exacts [le_add_of_nonneg_left hε, norm_fst_le v]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace U₁] [CompleteSpace U₂]
  [CompleteSpace W₁] [CompleteSpace W₂]
  {cut₂ : E →L[ℝ] E₂} {cutF₂ : F →L[ℝ] F₂} {glue₂ : E₂ →L[ℝ] E} {glueF₂ : F₂ →L[ℝ] F}
  {B₂ : U₂ →L[ℝ] F₂} {C₂ : E₂ →L[ℝ] W₂}

omit [NormedSpace ℝ U] in
private theorem norm_sub_le_zero_mul {v w : U} (h : v = w) (a : ℝ) : ‖v - w‖ ≤ 0 * a := by
  rw [h, sub_self, norm_zero, zero_mul]

/-- **Two pieces with further unknowns and equations** which live in one piece each. -/
theorem exists_equiv_stabilised (h₁ : IsPiece T T₁ cut cutF glue glueF ε)
    (h₂ : IsPiece T T₂ cut₂ cutF₂ glue₂ glueF₂ ε) (hsum : ∀ u, glue (cut u) + glue₂ (cut₂ u) = u)
    (hsumF : ∀ w, glueF (cutF w) + glueF₂ (cutF₂ w) = w) (hε : 0 ≤ ε)
    (hB₁ : ∀ u, cutF (glueF (B₁ u)) = B₁ u) (hB₁' : ∀ u, cutF₂ (glueF (B₁ u)) = 0)
    (hB₂ : ∀ u, cutF₂ (glueF₂ (B₂ u)) = B₂ u) (hB₂' : ∀ u, cutF (glueF₂ (B₂ u)) = 0)
    (hC₁ : ∀ x, C₁ (cut (glue x)) = C₁ x) (hC₁' : ∀ x, C₁ (cut (glue₂ x)) = 0)
    (hC₂ : ∀ x, C₂ (cut₂ (glue₂ x)) = C₂ x) (hC₂' : ∀ x, C₂ (cut₂ (glue x)) = 0)
    {S₁ : (E₁ × U₁) ≃L[ℝ] F₁ × W₁} {S₂ : (E₂ × U₂) ≃L[ℝ] F₂ × W₂}
    (hS₁ : (S₁ : E₁ × U₁ →L[ℝ] F₁ × W₁) = stabilised T₁ B₁ C₁)
    (hS₂ : (S₂ : E₂ × U₂ →L[ℝ] F₂ × W₂) = stabilised T₂ B₂ C₂) {c : ℝ} (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖S₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖S₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * ε) ≤ 1) :
    ∃ S : (E × (U₁ × U₂)) ≃L[ℝ] F × (W₁ × W₂), (S : E × (U₁ × U₂) →L[ℝ] F × (W₁ × W₂)) =
      stabilised T ((glueF ∘L B₁).coprod (glueF₂ ∘L B₂)) ((C₁ ∘L cut).prod (C₂ ∘L cut₂)) ∧
        ∀ w, ‖S.symm w‖ ≤ 8 * c * ‖w‖ := by
  have p₁ := h₁.stabilised (B := (glueF ∘L B₁).coprod (glueF₂ ∘L B₂))
    (C := (C₁ ∘L cut).prod (C₂ ∘L cut₂)) (B₁ := B₁) (C₁ := C₁) (p := .fst ℝ U₁ U₂)
    (i := .inl ℝ U₁ U₂) (p' := .fst ℝ W₁ W₂) (i' := .inl ℝ W₁ W₂) (η := 0)
    (fun u => by simp) norm_fst_le (fun w => by simp)
    (fun u => norm_sub_le_zero_mul (by simp [hB₁, hB₂']) _)
    (fun u => norm_sub_le_zero_mul (by simp) _) (fun u => norm_sub_le_zero_mul (by simp) _)
    (fun u => norm_sub_le_zero_mul (by simp [hC₁, hC₂']) _) hε le_rfl
  have p₂ := h₂.stabilised (B := (glueF ∘L B₁).coprod (glueF₂ ∘L B₂))
    (C := (C₁ ∘L cut).prod (C₂ ∘L cut₂)) (B₁ := B₂) (C₁ := C₂) (p := .snd ℝ U₁ U₂)
    (i := .inr ℝ U₁ U₂) (p' := .snd ℝ W₁ W₂) (i' := .inr ℝ W₁ W₂) (η := 0)
    (fun u => by simp) norm_snd_le (fun w => by simp)
    (fun u => norm_sub_le_zero_mul (by simp [hB₂, hB₁']) _)
    (fun u => norm_sub_le_zero_mul (by simp) _) (fun u => norm_sub_le_zero_mul (by simp) _)
    (fun u => norm_sub_le_zero_mul (by simp [hC₂, hC₁']) _) hε le_rfl
  rw [← hS₁, add_zero] at p₁
  rw [← hS₂, add_zero] at p₂
  exact exists_equiv_of_pieces p₁ p₂ (fun u => Prod.ext (hsum u.1) (by simp))
    (fun w => Prod.ext (hsumF w.1) (by simp)) hε hc0 hc₁ hc₂ hsmall

end FurtherProofs.PropertyP
