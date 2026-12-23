/-
Operators with further unknowns and equations on a manifold which is cut at two places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Two cuts and further unknowns and equations

A manifold is cut at two places into three pieces, and invertible operators with further unknowns
and equations on the pieces are glued in both orders.  If the first two pieces are glued first, the
sign of the result is compared with an operator which is glued from the first piece and one operator
over the rest: it is the relative sign over the rest.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.dealt`: cutting sections with further numbers.
* `FurtherProofs.InstantonKnot.Pieces.IsFar P S δ`: the further unknowns and equations of `S` live
  far from the cut.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsSplit.isInvertibleBy_together`: glued operators are
  invertible.
* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts.sign_glued`: relative signs.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

theorem Tail.norm_cons (n : ℕ) (p : (Fin n → ℝ) × Tail) : ‖cons n p‖ = ‖p‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg p)).2 fun k => ?_)
    (norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_,
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_⟩)
  · rw [cons_apply]
    split_ifs with h
    · exact (norm_le_pi_norm p.1 _).trans (norm_fst_le p)
    · exact (p.2.norm_coe_le_norm _).trans (norm_snd_le p)
  · have h := (cons n p).norm_coe_le_norm i
    rwa [cons_apply, dif_pos i.2] at h
  · have h := (cons n p).norm_coe_le_norm (k + n)
    rwa [cons_apply, dif_neg (by omega), Nat.add_sub_cancel] at h

theorem norm_append (m n : ℕ) (x : (Fin m → ℝ) × (Fin n → ℝ)) : ‖append m n x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_)
    (norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_,
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_⟩)
  · rw [append_apply]
    refine i.addCases (fun i => ?_) fun i => ?_
    · rw [Fin.append_left]
      exact (norm_le_pi_norm x.1 i).trans (norm_fst_le x)
    · rw [Fin.append_right]
      exact (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  · simpa [append_apply] using norm_le_pi_norm (append m n x) (Fin.castAdd n i)
  · simpa [append_apply] using norm_le_pi_norm (append m n x) (Fin.natAdd m i)

section Deal

variable {E₁ F₁ E₂ F₂ U U₁ U₂ W W₁ W₂ E F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {u : (U₁ × U₂) ≃L[ℝ] U} {w : (W₁ × W₂) ≃L[ℝ] W}

theorem deal_apply (x : (E₁ × E₂) × U) :
    deal E₁ E₂ u x = ((x.1.1, (u.symm x.2).1), (x.1.2, (u.symm x.2).2)) := rfl

theorem deal_symm_apply (x : (E₁ × U₁) × (E₂ × U₂)) :
    (deal E₁ E₂ u).symm x = ((x.1.1, x.2.1), u (x.1.2, x.2.2)) := rfl

theorem norm_deal_symm (hu : ∀ x, ‖u x‖ = ‖x‖) (x : (E₁ × U₁) × (E₂ × U₂)) :
    ‖(deal E₁ E₂ u).symm x‖ = ‖x‖ := by
  rw [deal_symm_apply, Prod.norm_mk, hu, Prod.norm_mk, Prod.norm_mk, Prod.norm_def, Prod.norm_def,
    Prod.norm_def]
  exact sup_sup_sup_comm _ _ _ _

theorem norm_deal (hu : ∀ x, ‖u x‖ = ‖x‖) (x : (E₁ × E₂) × U) : ‖deal E₁ E₂ u x‖ = ‖x‖ := by
  rw [← norm_deal_symm hu, ContinuousLinearEquiv.symm_apply_apply]

namespace Pieces

/-- Cutting sections with further numbers, which are dealt out by `u` and `w`. -/
noncomputable def dealt (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (u : (U₁ × U₂) ≃L[ℝ] U)
    (w : (W₁ × W₂) ≃L[ℝ] W) :
    Pieces (E × U) (F × W) ((E₁ × U₁) × (E₂ × U₂)) ((F₁ × W₁) × (F₂ × W₂)) where
  cut := (deal E₁ E₂ u : _ →L[ℝ] (E₁ × U₁) × (E₂ × U₂)) ∘L (P.extend U W).cut
  cutF := (deal F₁ F₂ w : _ →L[ℝ] (F₁ × W₁) × (F₂ × W₂)) ∘L (P.extend U W).cutF
  glue := (P.extend U W).glue ∘L ((deal E₁ E₂ u).symm : _ →L[ℝ] (E₁ × E₂) × U)
  glueF := (P.extend U W).glueF ∘L ((deal F₁ F₂ w).symm : _ →L[ℝ] (F₁ × F₂) × W)
  glue_cut x := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, glue_cut]
  glueF_cutF x := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, glueF_cutF]

variable {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {c ε δ : ℝ} {T : E →L[ℝ] F}
  {S : (E₁ × E₂) × U →L[ℝ] (F₁ × F₂) × W} {S₁ : E₁ × U₁ →L[ℝ] F₁ × W₁} {S₂ : E₂ × U₂ →L[ℝ] F₂ × W₂}

theorem IsBoundedBy.dealt (hP : P.IsBoundedBy c) (hc : 1 ≤ c) (hu : ∀ x, ‖u x‖ = ‖x‖)
    (hw : ∀ x, ‖w x‖ = ‖x‖) : (P.dealt u w).IsBoundedBy c := by
  have h := hP.extend (U := U) (W := W) hc
  exact ⟨fun x => (norm_deal hu ((P.extend U W).cut x)).trans_le (h.norm_cut x),
    fun x => (norm_deal hw ((P.extend U W).cutF x)).trans_le (h.norm_cutF x),
    fun x => (h.norm_glue _).trans_eq (congrArg (c * ·) (norm_deal_symm hu x)),
    fun x => (h.norm_glueF _).trans_eq (congrArg (c * ·) (norm_deal_symm hw x))⟩

/-- The further unknowns and equations of an operator on the pieces live far from the cut, up to
`δ`. -/
structure IsFar {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (P : Pieces E F E' F') (S : E' × U →L[ℝ] F' × W) (δ : ℝ) : Prop where
  norm_cutF_le (u : U) : ‖P.cutF (P.glueF (S (0, u)).1) - (S (0, u)).1‖ ≤ δ * ‖u‖
  norm_cut_le (v : E') : ‖(S (P.cut (P.glue v), 0)).2 - (S (v, 0)).2‖ ≤ δ * ‖v‖

/-- A glued operator splits into operators with further unknowns and equations. -/
theorem IsSplit.dealt (h : P.IsSplit T (corner S) ε) (hS : P.IsFar S δ)
    (hS₁₂ : ∀ x, deal F₁ F₂ w (S x) = S₁.prodMap S₂ (deal E₁ E₂ u x)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hu : ∀ x, ‖u x‖ = ‖x‖) (hw : ∀ x, ‖w x‖ = ‖x‖) :
    (P.dealt u w).IsSplit (P.glued T S) (S₁.prodMap S₂) (ε + δ) := by
  have h1 := h.glued hS.norm_cutF_le hS.norm_cut_le hε hδ
  refine ⟨fun x => ?_, fun v => ?_⟩
  · change ‖S₁.prodMap S₂ (deal E₁ E₂ u ((P.extend U W).cut x)) -
      deal F₁ F₂ w ((P.extend U W).cutF (P.glued T S x))‖ ≤ _
    rw [← hS₁₂, ← map_sub, norm_deal hw]
    exact h1.comm_cut x
  · have h2 : (deal F₁ F₂ w).symm (S₁.prodMap S₂ v) = S ((deal E₁ E₂ u).symm v) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hS₁₂, ContinuousLinearEquiv.apply_symm_apply]
    change ‖P.glued T S ((P.extend U W).glue ((deal E₁ E₂ u).symm v)) -
      (P.extend U W).glueF ((deal F₁ F₂ w).symm (S₁.prodMap S₂ v))‖ ≤ _
    rw [h2]
    exact (h1.comm_glue _).trans_eq (congrArg _ (norm_deal_symm hu v))

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [NormedSpace ℝ U₁] [NormedSpace ℝ U₂] in
private theorem norm_mk_fst_le (v : (E₁ × U₁) × (E₂ × U₂)) : ‖(v.1.1, v.2.1)‖ ≤ ‖v‖ :=
  norm_prod_le_iff.2 ⟨(norm_fst_le v.1).trans (norm_fst_le v),
    (norm_fst_le v.2).trans (norm_snd_le v)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
private theorem norm_mk_zero (x : E) : ‖(x, (0 : U))‖ = ‖x‖ := by
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg x)]

/-- An operator which ignores the further numbers. -/
private theorem IsSplit.prodMap_zero {T₁ : E₁ →L[ℝ] F₁} {T₂ : E₂ →L[ℝ] F₂}
    (h : P.IsSplit T (T₁.prodMap T₂) ε) (hε : 0 ≤ ε) (hw : ∀ x, ‖w x‖ = ‖x‖) :
    (P.dealt u w).IsSplit (T.prodMap 0) ((T₁.prodMap 0).prodMap (T₂.prodMap 0)) ε := by
  refine ⟨fun x => ?_, fun v => ?_⟩
  · have h1 (y : F₁ × F₂) : deal F₁ F₂ w (y, 0) = ((y.1, 0), (y.2, 0)) := by
      rw [deal_apply, map_zero]
      rfl
    change ‖((T₁ (P.cut x.1).1, 0), (T₂ (P.cut x.1).2, 0)) -
      deal F₁ F₂ w (P.cutF (T x.1), 0)‖ ≤ _
    rw [← h1 (T₁ (P.cut x.1).1, T₂ (P.cut x.1).2), ← map_sub, norm_deal hw, Prod.mk_sub_mk,
      sub_zero, norm_mk_zero]
    exact (h.comm_cut x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hε)
  · change ‖(T (P.glue (v.1.1, v.2.1)), (0 : W)) - (P.glueF (T₁ v.1.1, T₂ v.2.1), w (0, 0))‖ ≤ _
    rw [Prod.mk_zero_zero, map_zero, Prod.mk_sub_mk, sub_zero, norm_mk_zero]
    exact (h.comm_glue _).trans (mul_le_mul_of_nonneg_left (norm_mk_fst_le v) hε)

end Pieces

end Deal

section Triple

variable {U U₁₂ U₂₃ U₁ U₂ U₃ W W₁₂ W₂₃ W₁ W₂ W₃ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup U₁₂] [NormedSpace ℝ U₁₂] [NormedAddCommGroup U₂₃] [NormedSpace ℝ U₂₃]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
  [NormedAddCommGroup U₃] [NormedSpace ℝ U₃] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁₂] [NormedSpace ℝ W₁₂] [NormedAddCommGroup W₂₃] [NormedSpace ℝ W₂₃]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] {a : (U₁₂ × U₃) ≃L[ℝ] U} {b : (U₁ × U₂) ≃L[ℝ] U₁₂}
  {c : (U₁ × U₂₃) ≃L[ℝ] U} {d : (U₂ × U₃) ≃L[ℝ] U₂₃} {a' : (W₁₂ × W₃) ≃L[ℝ] W}
  {b' : (W₁ × W₂) ≃L[ℝ] W₁₂} {c' : (W₁ × W₂₃) ≃L[ℝ] W} {d' : (W₂ × W₃) ≃L[ℝ] W₂₃}

/-- The further numbers are dealt out to three pieces in two ways. -/
private theorem deal_deal (h : ∀ x₁ x₂ x₃, a (b (x₁, x₂), x₃) = c (x₁, d (x₂, x₃))) :
    (∀ y, (c.symm y).1 = (b.symm (a.symm y).1).1) ∧
    (∀ y, d.symm (c.symm y).2 = ((b.symm (a.symm y).1).2, (a.symm y).2)) ∧
    (∀ y₁ y, a.symm (c (y₁, y)) = (b (y₁, (d.symm y).1), (d.symm y).2)) ∧
    ∀ y y₃, c.symm (a (y, y₃)) = ((b.symm y).1, d ((b.symm y).2, y₃)) := by
  have h1 : ∀ y y₃, c.symm (a (y, y₃)) = ((b.symm y).1, d ((b.symm y).2, y₃)) := fun y y₃ => by
    rw [c.symm_apply_eq, ← h, Prod.mk.eta, b.apply_symm_apply]
  have h2 : ∀ y, c.symm y = ((b.symm (a.symm y).1).1, d ((b.symm (a.symm y).1).2, (a.symm y).2)) :=
    fun y => by rw [← h1, Prod.mk.eta, a.apply_symm_apply]
  refine ⟨fun y => congrArg Prod.fst (h2 y), fun y => ?_, fun y₁ y => ?_, h1⟩
  · rw [h2, d.symm_apply_apply]
  · rw [a.symm_apply_eq, h, Prod.mk.eta, d.apply_symm_apply]

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)}
  {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)} {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)}
  {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}

private theorem mk_mk_eq {X₁ X₂ Y₁ Y₂ : Type*} {x x' : X₁ × X₂} {y y' : Y₁ × Y₂} (h : x = x')
    (h' : y = y') : ((x.1, y.1), (x.2, y.2)) = ((x'.1, y'.1), (x'.2, y'.2)) := by rw [h, h']

namespace Pieces

/-- Further numbers do not see the place of the cut. -/
private theorem mixing_dealt {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} (v : (E₁ × U₁) × (E₂ × U₂)) :
    (P.dealt b b').mixing v = (P.mixing (v.1.1, v.2.1), 0) := by
  refine Prod.ext rfl ?_
  change (b.symm (b (v.1.2, v.2.2))).2 - v.2.2 = 0
  rw [b.symm_apply_apply, sub_self]

theorem IsTwoCuts.dealt (h : IsTwoCuts A B C D)
    (hu : ∀ x₁ x₂ x₃, a (b (x₁, x₂), x₃) = c (x₁, d (x₂, x₃)))
    (hw : ∀ x₁ x₂ x₃, a' (b' (x₁, x₂), x₃) = c' (x₁, d' (x₂, x₃))) :
    IsTwoCuts (A.dealt a a') (B.dealt b b') (C.dealt c c') (D.dealt d d') := by
  obtain ⟨u1, u2, u3, u4⟩ := deal_deal hu
  obtain ⟨w1, w2, w3, w4⟩ := deal_deal hw
  exact ⟨fun x => Prod.ext (h.cut_fst x.1) (u1 x.2), fun x => mk_mk_eq (h.cut_snd x.1) (u2 x.2),
    fun x₁ x => mk_mk_eq (h.cut_glue x₁.1 x.1) (u3 x₁.2 x.2),
    fun x x₃ => mk_mk_eq (h.cut_glue' x.1 x₃.1) (u4 x.2 x₃.2),
    fun x => Prod.ext (h.cutF_fst x.1) (w1 x.2), fun x => mk_mk_eq (h.cutF_snd x.1) (w2 x.2),
    fun x₁ x => mk_mk_eq (h.cutF_glueF x₁.1 x.1) (w3 x₁.2 x.2),
    fun x x₃ => mk_mk_eq (h.cutF_glueF' x.1 x₃.1) (w4 x.2 x₃.2),
    fun x₁ x₂ x₃ => Prod.ext (h.glueF_glueF x₁.1 x₂.1 x₃.1) (hw x₁.2 x₂.2 x₃.2)⟩

end Pieces

end Triple

section Sign

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {p q : ℕ} {P : Pieces E F E' F'} {T : E →L[ℝ] F}
  {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} {c δ : ℝ}

theorem Pieces.padded_glued : padded (P.glued T S) = P.glued T (padded S) :=
  ContinuousLinearMap.ext fun _ => rfl

@[simp]
theorem Pieces.corner_glued : corner (P.glued T S) = T :=
  ContinuousLinearMap.ext fun x => by
    rw [corner_apply, glued_apply]
    simp only [Prod.mk_zero_zero, map_zero, Prod.fst_zero, add_zero]

@[simp]
theorem corner_padded : corner (padded S) = corner S :=
  ContinuousLinearMap.ext fun x => by
    rw [corner_apply, padded_apply, map_zero]
    rfl

theorem Pieces.IsFar.padded (h : P.IsFar S δ) (hδ : 0 ≤ δ) : P.IsFar (padded S) δ where
  norm_cutF_le y := by
    have h1 : ‖((Tail.cons p).symm y).1‖ ≤ ‖y‖ := by
      have h2 := Tail.norm_cons p ((Tail.cons p).symm y)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h2
      exact (norm_fst_le _).trans_eq h2.symm
    exact (h.norm_cutF_le _).trans (mul_le_mul_of_nonneg_left h1 hδ)
  norm_cut_le v := by
    rw [padded_apply, padded_apply]
    dsimp only
    rw [map_zero, ← map_sub, Tail.norm_cons]
    refine norm_prod_le_iff.2 ⟨h.norm_cut_le v, ?_⟩
    simpa using mul_nonneg hδ (norm_nonneg v)

private theorem norm_mk_cons {X : Type*} [NormedAddCommGroup X] {n : ℕ} (x : X) (a : Fin n → ℝ)
    (y : Tail) : ‖(x, Tail.cons n (a, y))‖ = max ‖(x, a)‖ ‖y‖ := by
  rw [Prod.norm_mk, Tail.norm_cons, Prod.norm_mk, Prod.norm_mk, max_assoc]

theorem IsInvertibleBy.padded (h : IsInvertibleBy S c) (hc : 1 ≤ c) :
    IsInvertibleBy (padded S) c := by
  have h1 {k l m : ℝ} (hkl : k ≤ c * l) (hm : 0 ≤ m) : max k m ≤ c * max l m := by
    rw [mul_max_of_nonneg _ _ (zero_le_one.trans hc)]
    exact max_le_max hkl (le_mul_of_one_le_left hm hc)
  refine ⟨isInvertible_padded h.isInvertible, fun ⟨x, z⟩ => ?_, fun ⟨x, z⟩ => ?_⟩ <;>
  obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p).surjective z <;>
  rw [padded_cons, norm_mk_cons, norm_mk_cons, Prod.mk.eta]
  · exact h1 (h.norm_apply_le _) (norm_nonneg y)
  · exact h1 (h.norm_le _) (norm_nonneg y)

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {Q : Pieces E F (E₁ × E₂) (F₁ × F₂)} {ε : ℝ}

/-- A glued operator splits into two operators with further unknowns and equations. -/
private theorem isSplit_together (h : Q.IsSplit T ((corner S₁).prodMap (corner S₂)) ε)
    (hS : Q.IsFar (together S₁ S₂) ε) (hε : 0 ≤ ε) :
    (Q.dealt (append p₁ p₂) (append q₁ q₂)).IsSplit (Q.glued T (together S₁ S₂)) (S₁.prodMap S₂)
      (2 * ε) := by
  rw [two_mul]
  refine Pieces.IsSplit.dealt (by rwa [corner_together]) hS (fun ⟨x, z⟩ => ?_) hε hε
    (norm_append _ _) (norm_append _ _)
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective z
  rw [together_apply, deal_apply, deal_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- A glued operator splits into two operators with further unknowns and equations, a sequence of
them for the second one. -/
private theorem isSplit_padded (h : Q.IsSplit T ((corner S₁).prodMap (corner S₂)) ε)
    (hS : Q.IsFar (together S₁ S₂) ε) (hε : 0 ≤ ε) :
    (Q.dealt (Tail.cons p₁) (Tail.cons q₁)).IsSplit
      (padded (Q.glued T (together S₁ S₂))) (S₁.prodMap (padded S₂)) (2 * ε) := by
  rw [two_mul, Pieces.padded_glued]
  refine Pieces.IsSplit.dealt (by rwa [corner_padded, corner_together]) (hS.padded hε)
    (fun x => ?_) hε hε (Tail.norm_cons _) (Tail.norm_cons _)
  rw [padded_together]
  exact (deal F₁ F₂ (Tail.cons q₁)).apply_symm_apply _

/-- **A glued operator is invertible.** -/
theorem Pieces.IsSplit.isInvertibleBy_together [CompleteSpace E] [CompleteSpace F]
    (h : Q.IsSplit T ((corner S₁).prodMap (corner S₂)) ε) (hS : Q.IsFar (together S₁ S₂) ε)
    (hQ : Q.IsBoundedBy c) (h₁ : IsInvertibleBy S₁ c) (h₂ : IsInvertibleBy S₂ c) (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hsmall : 4 * c ^ 2 * ε ≤ 1) :
    IsInvertibleBy (Q.glued T (together S₁ S₂)) (2 * c ^ 3) :=
  (isSplit_together h hS hε).isInvertibleBy (hQ.dealt hc (norm_append _ _) (norm_append _ _))
    (h₁.prodMap h₂ (zero_le_one.trans hc)) hc (by positivity) (by linarith)

/-- The equations of the second operator do not see the place of the cut. -/
private theorem norm_snd_mixing_le (hS : Q.IsFar (together S₁ S₂) ε) (v : E₁ × E₂) :
    ‖(S₂ (Q.mixing v, 0)).2‖ ≤ ε * ‖v‖ := by
  have h1 := hS.norm_cut_le v
  have h2 (v : E₁ × E₂) : (together S₁ S₂ (v, 0)).2 =
      append q₁ q₂ ((S₁ (v.1, 0)).2, (S₂ (v.2, 0)).2) := by
    have h3 := together_apply (S₁ := S₁) (S₂ := S₂) v 0 0
    rw [Prod.mk_zero_zero, map_zero] at h3
    rw [h3]
  rw [h2, h2, ← map_sub, norm_append] at h1
  have h3 : (S₂ (Q.mixing v, 0)).2 = (S₂ ((Q.cut (Q.glue v)).2, 0)).2 - (S₂ (v.2, 0)).2 := by
    rw [← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_zero]
    rfl
  rw [h3]
  exact (norm_snd_le _).trans h1

end Sign

section Zero

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

/-- The equations of two operators side by side. -/
theorem together_zero_snd (x : E₁ × E₂) :
    (together S₁ S₂ (x, 0)).2 = append q₁ q₂ ((S₁ (x.1, 0)).2, (S₂ (x.2, 0)).2) := by
  rw [← map_zero (append p₁ p₂), ← Prod.mk_zero_zero, together_apply]

variable {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F}

/-- The further equations of a glued operator. -/
theorem glued_zero_snd (x : E) : (P.glued T (together S₁ S₂) (x, 0)).2 =
    append q₁ q₂ ((S₁ ((P.cut x).1, 0)).2, (S₂ ((P.cut x).2, 0)).2) := by
  rw [Pieces.glued_apply, together_zero_snd]

/-- The further unknowns of a glued operator. -/
theorem glued_zero_fst (a : Fin p₁ → ℝ) (b : Fin p₂ → ℝ) :
    (P.glued T (together S₁ S₂) (0, append p₁ p₂ (a, b))).1 =
      P.glueF ((S₁ (0, a)).1, (S₂ (0, b)).1) := by
  rw [Pieces.glued_apply, map_zero, zero_add, together_apply]
  rfl

end Zero

section Main

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)}
  {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)} {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)}
  {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)} {p₁ q₁ p₂ q₂ p₃ q₃ p q : ℕ}
  {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)} {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}
  {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)} {V : E₂₃ × (Fin p → ℝ) →L[ℝ] F₂₃ × (Fin q → ℝ)}
  {T T' : E →L[ℝ] F} {T₁₂ : E₁₂ →L[ℝ] F₁₂} {T₂₃ L : E₂₃ →L[ℝ] F₂₃} {L₂ : E₂ →L[ℝ] F₂}
  {L₃ : E₃ →L[ℝ] F₃} {c ε : ℝ}

/-- **The sign of an operator which is glued from three pieces**, relative to one which is glued
from the first piece and an operator over the rest: it is the relative sign over the rest.  All
operators over the rest look like `L` near the earlier cut. -/
theorem Pieces.IsTwoCuts.sign_glued [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁₂]
    [CompleteSpace F₁₂] [CompleteSpace E₁] [CompleteSpace E₂₃] [CompleteSpace F₂₃]
    (h : IsTwoCuts A B C D) (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c)
    (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε) (hsmall : 10 ^ 10 * c ^ 39 * ε ≤ 1)
    (hT₁₂ : B.IsSplit T₁₂ ((corner S₁).prodMap (corner S₂)) ε)
    (hT : A.IsSplit T (T₁₂.prodMap (corner S₃)) ε)
    (hT₂₃ : D.IsSplit T₂₃ ((corner S₂).prodMap (corner S₃)) ε)
    (hT' : C.IsSplit T' ((corner S₁).prodMap (corner V)) ε)
    (fA : A.IsFar (together (B.glued T₁₂ (together S₁ S₂)) S₃) ε)
    (fB : B.IsFar (together S₁ S₂) ε) (fC : C.IsFar (together S₁ V) ε)
    (fD : D.IsFar (together S₂ S₃) ε) (hL : D.IsSplit L (L₂.prodMap L₃) ε)
    (hV : ∀ v, ‖corner V (C.mixing v) - L (C.mixing v)‖ ≤ ε * ‖v‖)
    (hS₂ : ∀ v, ‖corner S₂ (B.mixing v) - L₂ (B.mixing v)‖ ≤ ε * ‖v‖) (h₁ : IsInvertibleBy S₁ c)
    (h₂ : IsInvertibleBy S₂ c) (h₃ : IsInvertibleBy S₃ c) (hVi : IsInvertibleBy V c)
    (hTT' : T - T' ∈ approximable E F) (hTV : T₂₃ - corner V ∈ approximable E₂₃ F₂₃) :
    sign (C.glued T' (together S₁ V)) (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃)) =
      sign V (D.glued T₂₃ (together S₂ S₃)) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hpow (n : ℕ) (hn : n ≤ 39) : c ^ n * ε ≤ 1 / 10 ^ 10 := by
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hn) hε
    linarith
  have h2 := hpow 2 (by norm_num)
  have hG₁₂ := hT₁₂.isInvertibleBy_together fB hB h₁ h₂ hc hε (by linarith)
  have hW := hT₂₃.isInvertibleBy_together fD hD h₂ h₃ hc hε (by linarith)
  have hG' := hT'.isInvertibleBy_together fC hC h₁ hVi hc hε (by linarith)
  have hc3 : c ≤ 2 * c ^ 3 := by linarith [le_self_pow₀ hc (show 3 ≠ 0 by norm_num)]
  have hG := IsSplit.isInvertibleBy_together (by rwa [corner_glued]) fA (hA.mono hc3) hG₁₂
    (h₃.mono hc3) (hc.trans hc3) hε (by linarith [hpow 6 (by norm_num)])
  have h3 := IsTwoCuts.dealt h (a := Tail.cons (p₁ + p₂)) (b := append p₁ p₂) (c := Tail.cons p₁)
    (d := Tail.cons p₂) (a' := Tail.cons (q₁ + q₂)) (b' := append q₁ q₂) (c' := Tail.cons q₁)
    (d' := Tail.cons q₂) Tail.cons_append Tail.cons_append
  refine h3.relSign_eq (ε := 2 * ε) (hA.dealt hc (Tail.norm_cons _) (Tail.norm_cons _))
    (hB.dealt hc (norm_append _ _) (norm_append _ _))
    (hC.dealt hc (Tail.norm_cons _) (Tail.norm_cons _))
    (hD.dealt hc (Tail.norm_cons _) (Tail.norm_cons _)) hc (by positivity) (by linarith)
    (isSplit_padded (by rwa [corner_glued]) fA hε) (isSplit_together hT₁₂ fB hε)
    (isSplit_padded hT₂₃ fD hε) (isSplit_padded hT' fC hε) (L := L.prodMap 0) (L₂ := L₂.prodMap 0)
    (L₃ := L₃.prodMap 0) ?_ (fun v => ?_) (fun v => ?_) h₁ h₂ (h₃.padded hc) (hVi.padded hc)
    (padded_sub_padded_mem hG'.isInvertible hG.isInvertible (by rwa [corner_glued, corner_glued]))
    (padded_sub_padded_mem hVi.isInvertible hW.isInvertible (by rwa [corner_glued]))
  · exact (hL.prodMap_zero hε (Tail.norm_cons _)).mono (by linarith)
  · have h4 := mul_le_mul_of_nonneg_left (norm_mk_fst_le v) hε
    have h5 := mul_nonneg hε (norm_nonneg v)
    rw [mixing_dealt, padded_apply]
    dsimp only
    rw [map_zero]
    refine norm_prod_le_iff.2 ⟨((hV _).trans h4).trans (by linarith), ?_⟩
    change ‖Tail.cons q ((V (C.mixing (v.1.1, v.2.1), 0)).2, 0) - 0‖ ≤ _
    rw [sub_zero, Tail.norm_cons, norm_mk_zero]
    exact ((norm_snd_mixing_le fC _).trans h4).trans (by linarith)
  · have h4 := mul_le_mul_of_nonneg_left (norm_mk_fst_le v) hε
    have h5 := mul_nonneg hε (norm_nonneg v)
    rw [mixing_dealt]
    refine norm_prod_le_iff.2 ⟨((hS₂ _).trans h4).trans (by linarith), ?_⟩
    change ‖(S₂ (B.mixing (v.1.1, v.2.1), 0)).2 - 0‖ ≤ _
    rw [sub_zero]
    exact ((norm_snd_mixing_le fB _).trans h4).trans (by linarith)

end Main

end FurtherProofs.InstantonKnot
