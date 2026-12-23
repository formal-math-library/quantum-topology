/-
Images of composite half-braidings under tensoring with an object.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairCells
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairOver

/-!
# Images of a composite half-braiding

The half-braiding of a tensor product `a ⊗ b` at `x` is a composite of five 1-morphisms. Its image
under tensoring with an object, on either side, is the composite of the five images, and the image
of the second hexagonator cancels the images of the outer associators.

## Main results

* `FurtherProofs.EmergentFermions.TwoTwo.core_mapCancel`: the image of a 2-cell that cancels two
  pairs of equivalences, under a homomorphism of bicategories.
* `FurtherProofs.EmergentFermions.TwoTwo.tensorRightIso3_hexagonCell`,
  `FurtherProofs.EmergentFermions.TwoTwo.tensorLeftIso3_hexagonCell`: the two images.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Pseudofunctor

noncomputable section

namespace FurtherProofs.EmergentFermions.TwoTwo

section Plain

variable {C D : Type*} [Bicategory C] [Bicategory D] (G : C ⥤ᵖ D) {o₀ o₁ o₂ o₃ o₄ o₅ : C}

/-- The image of a composite of five 1-cells is the composite of the images. -/
def mapComp₅ (f₁ : o₀ ⟶ o₁) (f₂ : o₁ ⟶ o₂) (f₃ : o₂ ⟶ o₃) (f₄ : o₃ ⟶ o₄) (f₅ : o₄ ⟶ o₅) :
    G.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≅ G.map f₁ ≫ G.map f₂ ≫ G.map f₃ ≫ G.map f₄ ≫ G.map f₅ :=
  G.mapComp _ _ ≪≫ whiskerLeftIso _ (G.mapComp _ _ ≪≫ whiskerLeftIso _ (G.mapComp _ _ ≪≫
    whiskerLeftIso _ (G.mapComp _ _)))

/-- The comparison of the image of a composite of five 1-cells lies over an identity. -/
theorem overCell_mapComp₅ (f₁ : o₀ ⟶ o₁) (f₂ : o₁ ⟶ o₂) (f₃ : o₂ ⟶ o₃) (f₄ : o₃ ⟶ o₄)
    (f₅ : o₄ ⟶ o₅) :
    G.OverCell (idNat (G.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅)))
      (G.compOver (idNat (G.map f₁)) (G.compOver (idNat (G.map f₂)) (G.compOver (idNat (G.map f₃))
        (G.compOver (idNat (G.map f₄)) (idNat (G.map f₅))))))
      (mapComp₅ G f₁ f₂ f₃ f₄ f₅).hom (𝟙 _) :=
  LegsComm.of_eq ((G.overCell_mapComp f₁ _).comp (((G.overCell_mapComp f₂ _).comp
    (((G.overCell_mapComp f₃ _).comp
      ((G.overCell_mapComp f₄ f₅).whiskerLeft _)).whiskerLeft _)).whiskerLeft _))
    rfl (congrArg _ (by simp))

/-- The image of a 2-cell that cancels a pair of equivalences at each end. -/
theorem core_mapCancel {p' : o₁ ⟶ o₀} {p : o₀ ⟶ o₁} {k : o₁ ⟶ o₂} {c : o₂ ⟶ o₃} {h : o₃ ⟶ o₄}
    {l : o₄ ⟶ o₅} {l' : o₅ ⟶ o₄} (ε : p' ≫ p ≅ 𝟙 o₁) (η : 𝟙 o₄ ≅ l ≫ l')
    (e : p' ≫ (p ≫ k ≫ c ≫ h ≫ l) ≫ l' ≅ k ≫ c ≫ h)
    (he : e.hom = 𝟙 _ ⊗≫ ε.hom ▷ (k ≫ c ≫ h ≫ l ≫ l') ⊗≫ (k ≫ c ≫ h) ◁ η.inv ⊗≫ 𝟙 _) :
    (mapIso3 G e).hom = 𝟙 _ ⊗≫ G.map p' ◁ (mapComp₅ G p k c h l).hom ▷ G.map l' ⊗≫
      (G.mapUnitIso ε.symm).inv ▷ (G.map k ≫ G.map c ≫ G.map h ≫ G.map l ≫ G.map l') ⊗≫
      (G.map k ≫ G.map c ≫ G.map h) ◁ (G.mapUnitIso η).inv ⊗≫ 𝟙 _ := by
  refine OverCell.unique_under (Bicategory.isEquivalence_id _) (overCell_mapIso3_base (F := G) e)
    (OverCell.bicategoricalComp (OverCell.refl _) <|
      OverCell.bicategoricalComp
        (((overCell_mapComp₅ G p k c h l).whiskerRight (idNat (G.map l'))).whiskerLeft
          (idNat (G.map p'))) <|
      OverCell.bicategoricalComp ((overCell_mapCounit ε).whiskerRight
        (G.compOver (idNat (G.map k)) (G.compOver (idNat (G.map c)) (G.compOver (idNat (G.map h))
          (G.compOver (idNat (G.map l)) (idNat (G.map l'))))))) <|
      OverCell.bicategoricalComp ((overCell_mapCounit η.symm).whiskerLeft
        (G.compOver (idNat (G.map k)) (G.compOver (idNat (G.map c)) (idNat (G.map h))))) <|
      OverCell.refl _) ?_
  rw [he]
  dsimp only [Iso.symm_hom]
  bicategory

end Plain

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {a b : C}
  (h : BraidFamily MC.toTensorAssociator a) (k : BraidFamily MC.toTensorAssociator b)

/-- The composite half-braiding, tensored with an object on the right. -/
def rightSplit (x y : C) : MC.tensorHom (tensorFamily h k x) (𝟙 y) ≅
    MC.tensorHom (MC.assocApp a b x) (𝟙 y) ≫ MC.tensorHom (MC.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫
      MC.tensorHom (MC.assocInvApp a x b) (𝟙 y) ≫ MC.tensorHom (MC.tensorHom (h x) (𝟙 b)) (𝟙 y) ≫
      MC.tensorHom (MC.assocApp x a b) (𝟙 y) :=
  mapComp₅ (tensorRightBy MC.toTensorAssociator y) _ _ _ _ _

/-- The composite half-braiding, tensored with an object on the left. -/
def leftSplit (x y : C) : MC.tensorHom (𝟙 x) (tensorFamily h k y) ≅
    MC.tensorHom (𝟙 x) (MC.assocApp a b y) ≫ MC.tensorHom (𝟙 x) (MC.tensorHom (𝟙 a) (k y)) ≫
      MC.tensorHom (𝟙 x) (MC.assocInvApp a y b) ≫ MC.tensorHom (𝟙 x) (MC.tensorHom (h y) (𝟙 b)) ≫
      MC.tensorHom (𝟙 x) (MC.assocApp y a b) :=
  mapComp₅ (tensorLeftBy MC.toTensorAssociator x) _ _ _ _ _

/-- The second hexagonator, tensored with an object on the right. -/
theorem tensorRightIso3_hexagonCell (x y : C) :
    (MC.tensorRightIso3 (hexagonCell h k x) y).hom =
      𝟙 _ ⊗≫ MC.tensorHom (MC.assocInvApp a b x) (𝟙 y) ◁ (rightSplit h k x y).hom ▷
        MC.tensorHom (MC.assocInvApp x a b) (𝟙 y) ⊗≫
      (MC.whiskerTensorRight (MC.assocCounitIso a b x).symm y).inv ▷
        (MC.tensorHom (MC.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫
          MC.tensorHom (MC.assocInvApp a x b) (𝟙 y) ≫
          MC.tensorHom (MC.tensorHom (h x) (𝟙 b)) (𝟙 y) ≫
          MC.tensorHom (MC.assocApp x a b) (𝟙 y) ≫ MC.tensorHom (MC.assocInvApp x a b) (𝟙 y)) ⊗≫
      (MC.tensorHom (MC.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫
          MC.tensorHom (MC.assocInvApp a x b) (𝟙 y) ≫
          MC.tensorHom (MC.tensorHom (h x) (𝟙 b)) (𝟙 y)) ◁
        (MC.whiskerTensorRight (MC.assocUnitIso x a b) y).inv ⊗≫ 𝟙 _ := by
  rw [tensorRightIso3_eq, whiskerTensorRight_eq, whiskerTensorRight_eq]
  exact core_mapCancel ((ModuleTwoCategory.regular MC).freePseudofunctor y)
    (MC.assocCounitIso a b x) (MC.assocUnitIso x a b) (hexagonCell h k x) rfl

/-- The second hexagonator, tensored with an object on the left. -/
theorem tensorLeftIso3_hexagonCell (x y : C) :
    (MC.tensorLeftIso3 x (hexagonCell h k y)).hom =
      𝟙 _ ⊗≫ MC.tensorHom (𝟙 x) (MC.assocInvApp a b y) ◁ (leftSplit h k x y).hom ▷
        MC.tensorHom (𝟙 x) (MC.assocInvApp y a b) ⊗≫
      (MC.whiskerTensorLeft x (MC.assocCounitIso a b y).symm).inv ▷
        (MC.tensorHom (𝟙 x) (MC.tensorHom (𝟙 a) (k y)) ≫
          MC.tensorHom (𝟙 x) (MC.assocInvApp a y b) ≫
          MC.tensorHom (𝟙 x) (MC.tensorHom (h y) (𝟙 b)) ≫
          MC.tensorHom (𝟙 x) (MC.assocApp y a b) ≫ MC.tensorHom (𝟙 x) (MC.assocInvApp y a b)) ⊗≫
      (MC.tensorHom (𝟙 x) (MC.tensorHom (𝟙 a) (k y)) ≫
          MC.tensorHom (𝟙 x) (MC.assocInvApp a y b) ≫
          MC.tensorHom (𝟙 x) (MC.tensorHom (h y) (𝟙 b))) ◁
        (MC.whiskerTensorLeft x (MC.assocUnitIso y a b)).inv ⊗≫ 𝟙 _ := by
  rw [tensorLeftIso3_eq, whiskerTensorLeft_eq, whiskerTensorLeft_eq]
  exact core_mapCancel ((ModuleTwoCategory.regular MC).actBy x)
    (MC.assocCounitIso a b y) (MC.assocUnitIso y a b) (hexagonCell h k y) rfl

end FurtherProofs.EmergentFermions.TwoTwo

end
