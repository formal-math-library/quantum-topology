/-
Cells pasted from involutive cells are involutive.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.RelatedAction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Involutive

/-!
# Pastings of involutive cells

A cell at a tensor product that is pasted from involutive cells at the factors is involutive.

* `FurtherProofs.EmergentFermions.IsInvolutive.paste`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- The image of a composite of two 2-morphisms, followed by further ones. -/
theorem map₂_legs {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (T : B ⥤ᵖ C) {a b c : B}
    {p p' : a ⟶ b} {q q' : b ⟶ c} {r t : a ⟶ c} (η : p ⟶ p') (θ : q ⟶ q') (β : p' ≫ q' ⟶ r)
    (γ : r ⟶ t) :
    ((T.map₂ η ▷ T.map q ≫ T.map p' ◁ T.map₂ θ) ≫ (T.mapComp p' q').inv ≫ T.map₂ β) ≫ T.map₂ γ =
      (T.mapComp p q).inv ≫ T.map₂ ((η ▷ q ≫ p' ◁ θ) ≫ β ≫ γ) := by
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' a'' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}

/-- The composite of two cells is their pasting, up to the composition constraints of the legs. -/
theorem legsComm_sqVPaste_compCellAt {f : a ⟶ a'} {g : a' ⟶ a''} {y : D} (γ : CellAt h h' f y)
    (δ : CellAt h' h'' g y) :
    LegsComm (sqVPaste γ δ) (compCellAt γ δ) (rightComp f g y).inv (leftComp y f g).inv := by
  unfold LegsComm
  simp only [compCellAt, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, inv_hom_whiskerRight_assoc, Category.assoc]

/-- A cell at a tensor product, read with the tensor product of two identities. -/
theorem legsComm_atTensor {f : a ⟶ a'} {x y : D} (ε : CellAt h h' f (S.tensorObj x y)) :
    LegsComm ε (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _ ≪≫ ε ≪≫
        whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)))
      (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y).symm).hom
      (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)).hom := by
  change (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)).inv ▷ _ ≫ _ = _
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, inv_hom_whiskerRight_assoc]

variable {s : a ⟶ a} {μ : s ≫ s ≅ 𝟙 a}

/-- A cell is involutive if and only if its pasting with itself is the identity cell. -/
theorem isInvolutive_iff {y : D} {γ : CellAt h h s y} : IsInvolutive μ γ ↔
    LegsComm (sqVPaste γ γ) (idCell h y)
      ((tensorator S.tensor s s (𝟙 y) (𝟙 y)).hom ≫ S.tensor.map₂ (μ.hom ×ₘ (λ_ (𝟙 y)).hom))
      ((tensorator S.tensor (𝟙 y) (𝟙 y) s s).hom ≫ S.tensor.map₂ ((λ_ (𝟙 y)).hom ×ₘ μ.hom)) := by
  have hr : (rightComp (S := S) s s y).inv ≫ rightMap₂ μ.hom y =
      (tensorator S.tensor s s (𝟙 y) (𝟙 y)).hom ≫ S.tensor.map₂ (μ.hom ×ₘ (λ_ (𝟙 y)).hom) := by
    rw [rightComp_inv_eq, Category.assoc]
    refine congrArg (_ ≫ ·) ((PrelaxFunctor.map₂_comp _ _ _).symm.trans ?_)
    exact congrArg S.tensor.map₂ (Prod.ext (Category.id_comp _) (Category.comp_id _))
  have hl : (leftComp (S := S) y s s).inv ≫ leftMap₂ y μ.hom =
      (tensorator S.tensor (𝟙 y) (𝟙 y) s s).hom ≫ S.tensor.map₂ ((λ_ (𝟙 y)).hom ×ₘ μ.hom) := by
    rw [leftComp_inv_eq, Category.assoc]
    refine congrArg (_ ≫ ·) ((PrelaxFunctor.map₂_comp _ _ _).symm.trans ?_)
    exact congrArg S.tensor.map₂ (Prod.ext (Category.comp_id _) (Category.id_comp _))
  rw [← hr, ← hl]
  refine ⟨(legsComm_sqVPaste_compCellAt γ γ).comp, fun h₁ => ?_⟩
  have h₂ := (LegsComm.inv (rightComp s s y).symm (leftComp y s s).symm
    (legsComm_sqVPaste_compCellAt γ γ)).comp h₁
  simp only [Iso.symm_inv, Iso.hom_inv_id_assoc] at h₂
  exact h₂

/-- **Pastings of involutive cells are involutive.** -/
theorem IsInvolutive.paste {R : ∀ x y, MonoidalityCell S h x y} {y z : D} {γ : CellAt h h s y}
    {δ : CellAt h h s z} {ε : CellAt h h s (S.tensorObj y z)} (hγ : IsInvolutive μ γ)
    (hδ : IsInvolutive μ δ) (H : CellsPaste R R γ δ ε) : IsInvolutive μ ε := by
  have hN := LegsComm.comp (S.tensorNat_sqVPaste γ γ (idNat (𝟙 z)) (idNat (𝟙 z)))
    (S.tensorNat_legs (isInvolutive_iff.1 hγ) (legsComm_idNat_sqVPaste z))
  have hP := LegsComm.comp (S.tensorNat_sqVPaste (idNat (𝟙 y)) (idNat (𝟙 y)) δ δ)
    (S.tensorNat_legs (legsComm_idNat_sqVPaste y) (isInvolutive_iff.1 hδ))
  have hM := legsComm_assocNat_comp (S := S) (λ_ (𝟙 y)).hom μ.hom (λ_ (𝟙 z)).hom
  have hH : SquareComm _ _ _ _ := H
  have hv := hH.sqVPaste hH
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at hv
  have h₁ := (LegsComm.pasteNat hN (hM.pasteNat hP)).congr_ends (R y z).symm (R y z).symm
    (SquareComm.inv _ _ hv) (SquareComm.inv _ _ (cellMonoidal_idCell R y z))
  have h₂ := LegsComm.cancel_left_pasteNat (assocApp_whiskerLeft_inj _ _ _)
    (legsComm_assocNat_comp (S := S) μ.hom (λ_ (𝟙 y)).hom (λ_ (𝟙 z)).hom) h₁
  have h₃ := legsComm_cancel_right_pasteNat (assocApp_whiskerRight_inj _ _ _)
    (legsComm_assocNat_comp (S := S) (λ_ (𝟙 y)).hom (λ_ (𝟙 z)).hom μ.hom) h₂
  have h₄ := ((legsComm_atTensor ε).sqVPaste (legsComm_atTensor ε)).comp h₃
  have h₅ := h₄.comp (LegsComm.inv (S.tensorHomIso (Iso.refl (𝟙 a)) (S.tensorIdIso y z).symm)
    (S.tensorHomIso (S.tensorIdIso y z).symm (Iso.refl (𝟙 a)))
    (legsComm_cellAtTensor (idCell h) y z))
  let t := (tensorator S.tensor (𝟙 y) (𝟙 y) (𝟙 z) (𝟙 z)).hom ≫
    S.tensor.map₂ ((λ_ (𝟙 y)).hom ×ₘ (λ_ (𝟙 z)).hom)
  have e : ((S.tensorIdIso y z).inv ▷ 𝟙 _ ≫ S.tensorHom (𝟙 y) (𝟙 z) ◁ (S.tensorIdIso y z).inv) ≫
      t ≫ (S.tensorIdIso y z).hom = (λ_ (𝟙 (S.tensorObj y z))).hom := by
    rw [← Category.assoc, tensorIdIso_inv_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e' : (𝟙 s ▷ s ≫ s ◁ 𝟙 s) ≫ μ.hom ≫ 𝟙 (𝟙 a) = μ.hom := by simp
  have hr := (map₂_legs S.tensor (p := s ×ₘ 𝟙 (S.tensorObj y z)) (q := s ×ₘ 𝟙 (S.tensorObj y z))
    (𝟙 s ×ₘ (S.tensorIdIso y z).inv) (𝟙 s ×ₘ (S.tensorIdIso y z).inv) (μ.hom ×ₘ t)
    (𝟙 (𝟙 a) ×ₘ (S.tensorIdIso y z).hom)).trans
      (congrArg (fun u => _ ≫ S.tensor.map₂ u)
        (show _ = (μ.hom ×ₘ (λ_ (𝟙 (S.tensorObj y z))).hom) from Prod.ext e' e))
  have hl := (map₂_legs S.tensor (p := 𝟙 (S.tensorObj y z) ×ₘ s) (q := 𝟙 (S.tensorObj y z) ×ₘ s)
    ((S.tensorIdIso y z).inv ×ₘ 𝟙 s) ((S.tensorIdIso y z).inv ×ₘ 𝟙 s) (t ×ₘ μ.hom)
    ((S.tensorIdIso y z).hom ×ₘ 𝟙 (𝟙 a))).trans
      (congrArg (fun u => _ ≫ S.tensor.map₂ u)
        (show _ = ((λ_ (𝟙 (S.tensorObj y z))).hom ×ₘ μ.hom) from Prod.ext e e'))
  exact isInvolutive_iff.2 ((congrArg (fun u => u ▷ _ ≫ _) hr.symm).trans
    (h₅.trans (congrArg (fun u => _ ≫ _ ◁ u) hl)))

end FurtherProofs.EmergentFermions
