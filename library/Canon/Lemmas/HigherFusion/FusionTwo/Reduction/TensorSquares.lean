/-
The squares of `𝟙 Y ⊗ r` followed by the right unitor.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Detection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitMem

/-!
# Tensoring a 1-morphism into the unit on the left

For `r : z ⟶ I` and an object `Y` the square of `(𝟙 Y ⊗ r) ≫ r_Y` is, up to a natural isomorphism,
the square of the associator followed by the image under `Y ⊗ -` of a square over `z`.

* `HigherFusion.Reduction.projection_conjSquare`: projections after moving the source.
* `HigherFusion.Reduction.isNatural_mu`: the middle 2-unitor as a natural 2-morphism.
* `HigherFusion.Reduction.exists_natural_iso_tensor`: the natural isomorphism.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Bicat

variable {D : Type u} [Bicategory.{w, v} D] {X Y Z : D} {tX tX' : X ⟶ X} {tY : Y ⟶ Y}
  {tZ : Z ⟶ Z} {F : X ⟶ Y}

/-- Pasting after moving the source. -/
theorem pasteSquare_conjSquare {tY' : Y ⟶ Y} (φX : tX ≅ tX') (φY : tY ≅ tY') {G : Y ⟶ Z}
    (σ : F ≫ tY ≅ tX ≫ F) (τ : G ≫ tZ ≅ tY ≫ G) :
    pasteSquare (conjSquare φX φY σ) (conjSquare φY (Iso.refl tZ) τ) =
      conjSquare φX (Iso.refl tZ) (pasteSquare σ τ) := by
  ext
  simp only [pasteSquare, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_inv]
  calc _ = 𝟙 _ ⊗≫ F ◁ τ.hom ⊗≫ F ◁ (φY.hom ≫ φY.inv) ▷ G ⊗≫ σ.hom ▷ G ⊗≫
        φX.hom ▷ F ▷ G ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The projection after moving the source. -/
theorem projection_conjSquare (φX : tX ≅ tX') {εX : tX ⟶ 𝟙 X} {εY : tY ⟶ 𝟙 Y}
    (σ : F ≫ tY ≅ tX ≫ F) (c : 𝟙 Y ⟶ tY ≫ tY) :
    projection (conjSquare φX (Iso.refl tY) σ) (φX.inv ≫ εX) εY c = projection σ εX εY c := by
  simp [projection, leftAct, conjSquare]

end Bicat

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)
  {A : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (μ : A ≫ A ⟶ A)
  (η : 𝟙 MC.tensorUnit.unit ⟶ A) (Y : M)

/-- The pseudofunctor `Y ⊗ -`. -/
abbrev leftTensor : M ⥤ᵖ M :=
  (Bicategory.Prod.sectR Y M).toPseudofunctor.comp MC.tensor

variable (A) in
/-- The square of the right unitor of `Y` tensored with `𝟙`, before moving the source. -/
def rAppSquare :=
  mapSquare MC.tensor
    (tX := (MC.tensorHom (𝟙 Y) (𝟙 MC.tensorUnit.unit) ×ₘ A :
      (MC.tensorObj Y MC.tensorUnit.unit, MC.tensorUnit.unit) ⟶ _))
    (tY := (𝟙 Y ×ₘ A : (Y, MC.tensorUnit.unit) ⟶ _))
    (F := (MC.tensorUnit.rApp Y ×ₘ 𝟙 MC.tensorUnit.unit :
      (MC.tensorObj Y MC.tensorUnit.unit, MC.tensorUnit.unit) ⟶ (Y, MC.tensorUnit.unit)))
    (Iso.prod (MC.tensorUnit.rNat (𝟙 Y)).symm (idNat A).symm)

/-- The square of the right unitor is this square with the source moved. -/
theorem naturality_rApp :
    (endMonad MC.toTensorAssociator μ η).t.naturality (MC.tensorUnit.rApp Y) =
      conjSquare (leftTripleIso MC.toTensorAssociator A Y MC.tensorUnit.unit) (Iso.refl _)
        (rAppSquare MC A Y) := by
  have hR : (partialObj MC.tensor MC.tensorUnit.unit).mapId Y =
      MC.tensor.mapId (Y, MC.tensorUnit.unit) :=
    Iso.ext ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _))
  have e : (Iso.refl _ : MC.tensorHom (𝟙 Y) A ≅ _) =
      MC.tensor.map₂Iso (Iso.refl (𝟙 Y ×ₘ A : (Y, MC.tensorUnit.unit) ⟶ _)) :=
    Iso.ext (MC.tensor.map₂_id _).symm
  rw [e]
  refine ((conjSquare_mapSquare _ _ _).trans (congrArg (mapSquare MC.tensor)
    (Iso.ext (Prod.ext ?_ ?_)))).symm
  · have h := congrArg Iso.hom (conjSquare_transSquare_id MC.tensorUnit.rightUnitor.hom (X := Y))
    rw [show ((Bicategory.Prod.sectL M MC.tensorUnit.unit).toPseudofunctor.comp MC.tensor).mapId Y
      = _ from hR] at h
    exact h
  · change 𝟙 MC.tensorUnit.unit ◁ 𝟙 A ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ 𝟙 A ▷ 𝟙 MC.tensorUnit.unit =
      (λ_ A).hom ≫ (ρ_ A).inv
    simp

/-- Images under `Y ⊗ -` as images of pairs. -/
theorem mapSquare_leftTensor {X X' : M} {tX : X ⟶ X} {tX' : X' ⟶ X'} {F : X ⟶ X'}
    (σ : F ≫ tX' ≅ tX ≫ F) :
    mapSquare (leftTensor MC Y) σ = mapSquare MC.tensor
      (tX := (𝟙 Y ×ₘ tX : (Y, X) ⟶ (Y, X))) (tY := (𝟙 Y ×ₘ tX' : (Y, X') ⟶ (Y, X')))
      (F := (𝟙 Y ×ₘ F : (Y, X) ⟶ (Y, X'))) (Iso.prod (idSquare (𝟙 Y)) σ) := by
  ext
  rw [mapSquare_hom, mapSquare_hom]
  refine (map₂_inner_merge MC.tensor _ _ _ _ _).trans (congrArg (fun x => _ ≫ x ≫ _)
    (congrArg MC.tensor.map₂ (Prod.ext ?_ ?_)))
  · change _ ≫ 𝟙 (𝟙 Y) ≫ _ = (λ_ (𝟙 Y)).hom ≫ (ρ_ (𝟙 Y)).inv
    simp [unitors_equal]
  · exact (Category.id_comp _).trans (Category.comp_id _)

/-- The middle 2-unitor commutes with the squares. -/
theorem isNatural_mu :
    IsNatural (rAppSquare MC A Y)
      (pasteSquare (assocSquare MC.toTensorAssociator A Y MC.tensorUnit.unit)
        (mapSquare (leftTensor MC Y) (transSquare MC.tensorUnit.leftUnitor.hom A)))
      (MC.twoUnitors.mu Y MC.tensorUnit.unit).hom := by
  have h := MC.twoUnitors.mu_naturality (𝟙 Y) A
  have e₁ : (rAppSquare MC A Y).hom =
      (MC.tensorNat (MC.tensorUnit.rNat (𝟙 Y)) (idNat A)).inv :=
    (tensorNat_symm MC (MC.tensorUnit.rNat (𝟙 Y)) (idNat A)).symm
  have e₃ : (mapSquare (leftTensor MC Y) (transSquare MC.tensorUnit.leftUnitor.hom A)).hom =
      (MC.tensorNat (idNat (𝟙 Y)) (MC.tensorUnit.lNat A)).inv :=
    (congrArg Iso.hom (mapSquare_leftTensor MC Y _)).trans
      (tensorNat_symm MC (idNat (𝟙 Y)) (MC.tensorUnit.lNat A)).symm
  have e₂ : (pasteSquare (assocSquare MC.toTensorAssociator A Y MC.tensorUnit.unit)
      (mapSquare (leftTensor MC Y) (transSquare MC.tensorUnit.leftUnitor.hom A))).hom =
      (pasteNat (MC.assocNat (𝟙 Y) (𝟙 MC.tensorUnit.unit) A)
        (MC.tensorNat (idNat (𝟙 Y)) (MC.tensorUnit.lNat A))).inv := by
    rw [pasteNat_symm, ← e₃]
    rfl
  unfold IsNatural
  refine (congrArg (_ ≫ ·) e₂).trans (Eq.trans ?_ (congrArg (· ≫ _) e₁.symm))
  exact (Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq _).mpr h.symm))

variable {z : M} (r : z ⟶ MC.tensorUnit.unit)

/-- The square of `(𝟙 Y ⊗ r) ≫ r_Y`, read through the associator. -/
theorem exists_natural_iso_tensor :
    let T := endMonad MC.toTensorAssociator μ η
    ∃ i : (tensorLeftAssoc MC.tensor).map
          ((𝟙 Y ×ₘ r) ×ₘ 𝟙 MC.tensorUnit.unit :
            ((Y, z), MC.tensorUnit.unit) ⟶ ((Y, MC.tensorUnit.unit), MC.tensorUnit.unit)) ≫
          MC.tensorHom (MC.tensorUnit.rApp Y) (𝟙 MC.tensorUnit.unit) ≅
        MC.assocApp Y z MC.tensorUnit.unit ≫ (leftTensor MC Y).map
          ((partialObj MC.tensor MC.tensorUnit.unit).map r ≫
            MC.tensorUnit.lApp MC.tensorUnit.unit),
      IsNatural
        (pasteSquare (mapSquare (tensorLeftAssoc MC.tensor)
            (tripleSquare A (e := MC.tensorUnit.unit) (𝟙 Y) r))
          (rAppSquare MC A Y))
        (pasteSquare (assocSquare MC.toTensorAssociator A Y z)
          (mapSquare (leftTensor MC Y)
            (pasteSquare (T.t.naturality r) (transSquare MC.tensorUnit.leftUnitor.hom A))))
        i.hom := by
  intro T
  let σa := assocSquare MC.toTensorAssociator A Y z
  let σa' := assocSquare MC.toTensorAssociator A Y MC.tensorUnit.unit
  let mf := mapSquare (tensorLeftAssoc MC.tensor)
    (tripleSquare A (e := MC.tensorUnit.unit) (𝟙 Y) r)
  let m2 := mapSquare (leftTensor MC Y) (transSquare MC.tensorUnit.leftUnitor.hom A)
  let mRA := mapSquare (tensorRightAssoc MC.tensor)
    (tripleSquare A (e := MC.tensorUnit.unit) (𝟙 Y) r)
  have hRA : mRA = mapSquare (leftTensor MC Y) (T.t.naturality r) := by
    refine (mapSquare_rightTriple MC.toTensorAssociator A μ η (𝟙 Y) r).trans ?_
    refine Eq.trans ?_ (mapSquare_leftTensor MC Y _).symm
    refine congrArg (mapSquare MC.tensor) (Iso.ext (Prod.ext ?_ rfl))
    change (ρ_ (𝟙 Y)).hom ≫ (λ_ (𝟙 Y)).inv = (λ_ (𝟙 Y)).hom ≫ (ρ_ (𝟙 Y)).inv
    rw [unitors_equal, unitors_inv_equal]
  refine ⟨whiskerLeftIso _ (MC.twoUnitors.mu Y MC.tensorUnit.unit) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (MC.associator.hom.naturality
      ((𝟙 Y ×ₘ r) ×ₘ 𝟙 MC.tensorUnit.unit :
        ((Y, z), MC.tensorUnit.unit) ⟶ ((Y, MC.tensorUnit.unit), MC.tensorUnit.unit))) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((leftTensor MC Y).mapComp _ _).symm, ?_⟩
  have h₁ := (isNatural_mu MC (A := A) Y).whiskerLeft mf
  have h₂ : IsNatural (pasteSquare mf (pasteSquare σa' m2))
      (pasteSquare (pasteSquare mf σa') m2) (α_ _ _ _).inv :=
    IsNatural.inv (isNatural_associator mf σa' m2)
  have h₃ := (isNatural_naturality MC.associator.hom
    (tripleSquare A (e := MC.tensorUnit.unit) (𝟙 Y) r)).whiskerRight m2
  have h₄ := isNatural_associator σa mRA m2
  have h₅ := IsNatural.whiskerLeft σa
    (IsNatural.inv (isNatural_mapSquare_comp (leftTensor MC Y) (T.t.naturality r)
      (transSquare MC.tensorUnit.leftUnitor.hom A)))
  rw [← hRA] at h₅
  exact h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅)))

end HigherFusion.Reduction
