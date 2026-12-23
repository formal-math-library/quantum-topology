/-
The shuffle polytope of two half-braided objects past two.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Hexagonators
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo.Plain

/-!
# The braiding of two half-braided objects with two

The monoidality cell of a composite half-braiding is pasted from those of its factors, so the two
ways in which two half-braided objects pass two others agree.

## Main results

* `FurtherProofs.EmergentFermions.CentreLaws.shuffleTwoTwo`: the law of the braiding of a product
  of two objects with a product of two.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

namespace TwoTwo

/-- The triangle of an associator tensored with an object on the right. -/
theorem triangle_tensorRight (x a b y : C) :
    (MC.whiskerTensorRight (MC.assocUnitIso x a b) y).hom ▷
          MC.tensorHom (MC.assocApp x a b) (𝟙 y) ⊗≫
        MC.tensorHom (MC.assocApp x a b) (𝟙 y) ◁
          (MC.whiskerTensorRight (MC.assocCounitIso x a b).symm y).inv =
      (λ_ (MC.tensorHom (MC.assocApp x a b) (𝟙 y))).hom ≫ (ρ_ _).inv := by
  rw [← tensorAdjunction_id_right_unit y (MC.assocAdjunction x a b) _ rfl,
    ← tensorAdjunction_id_right_counit y (MC.assocAdjunction x a b) _ rfl]
  exact (MC.tensorAdjunction (MC.assocAdjunction x a b) (Adjunction.id y)).left_triangle

/-- The triangle of an associator tensored with an object on the left. -/
theorem triangle_tensorLeft (x a b y : C) :
    (MC.whiskerTensorLeft x (MC.assocUnitIso a b y)).hom ▷
          MC.tensorHom (𝟙 x) (MC.assocApp a b y) ⊗≫
        MC.tensorHom (𝟙 x) (MC.assocApp a b y) ◁
          (MC.whiskerTensorLeft x (MC.assocCounitIso a b y).symm).inv =
      (λ_ (MC.tensorHom (𝟙 x) (MC.assocApp a b y))).hom ≫ (ρ_ _).inv := by
  rw [← tensorAdjunction_id_left_unit x (MC.assocAdjunction a b y) _ rfl,
    ← tensorAdjunction_id_left_counit x (MC.assocAdjunction a b y) _ rfl]
  exact (MC.tensorAdjunction (Adjunction.id x) (MC.assocAdjunction a b y)).left_triangle

/-- The associators between two monoidality cells are moved by the conjugate of the pentagonator. -/
theorem middleAssociators_hom (a b x y : C) :
    (middleAssociators (a := a) (b := b) MC.pentagonator x y).hom =
      𝟙 _ ⊗≫ MC.tensorHom (𝟙 a) (MC.assocApp x y b) ◁ (MC.pentagonator.conjApp a x y b).inv ⊗≫
        (MC.whiskerTensorLeft a (MC.assocUnitIso x y b)).inv ▷
          (MC.assocInvApp a (MC.tensorObj x y) b ≫ MC.tensorHom (MC.assocInvApp a x y) (𝟙 b)) ⊗≫
        𝟙 _ :=
  core_middle (MC.whiskerTensorLeft a (MC.assocUnitIso x y b))
    (MC.whiskerTensorLeft a (MC.assocCounitIso x y b).symm).inv
    (MC.assocUnitIso (MC.tensorObj a x) y b) (MC.assocCounitIso (MC.tensorObj a x) y b).hom
    (MC.assocCounitIso a (MC.tensorObj x y) b) (pentagonLeftIso MC.pentagonator a x y b)
    (MC.pentagonator.conjApp a x y b) (triangle_tensorLeft a x y b)
    (MC.assocAdjunction (MC.tensorObj a x) y b).right_triangle
    (leftMate_conjApp MC.pentagonator a x y b)

end TwoTwo

open TwoTwo

/-- **The shuffle polytope of two half-braided objects past two.** -/
theorem CentreLaws.shuffleTwoTwo (L : CentreLaws MC) :
    L.hexagonators.ShuffleTwoTwo L.pentagonator := fun X Y Z W => by
  obtain ⟨a, h⟩ := X
  obtain ⟨b, k⟩ := Y
  obtain ⟨x, _⟩ := Z
  obtain ⟨y, _⟩ := W
  let R := (tensorMonoidality MC.pentagonator h.monoidality k.monoidality x y).inv
  let H := (hexagonCell h.app k.app (MC.tensorObj x y)).hom
  have hR : R ≫ MC.assocApp (MC.tensorObj a b) x y ◁
      𝟙 (tensorFamily h.app k.app (MC.tensorObj x y)) ▷ MC.assocApp x y (MC.tensorObj a b) = R := by
    rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  have hH : MC.assocInvApp a b (MC.tensorObj x y) ◁
      𝟙 (tensorFamily h.app k.app (MC.tensorObj x y)) ▷ MC.assocInvApp (MC.tensorObj x y) a b ≫ H =
        H := by
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  exact Subtype.ext ((core_replace (Iso.refl (tensorFamily h.app k.app (MC.tensorObj x y))) R
      (MC.pentagonator.leftMate a b x y) (MC.pentagonator.rightMate x y a b) H hR hH).trans
    (core_twoTwo (rightSplit h.app k.app x y).hom (leftSplit h.app k.app x y).hom
      (MC.pentagonator.app a b x y) (MC.pentagonator.app x y a b)
      (MC.whiskerTensorRight (MC.assocCounitIso a b x).symm y).inv
      (MC.assocUnitIso a b (MC.tensorObj x y)).hom (MC.assocCounitIso a b (MC.tensorObj x y)).hom
      (MC.whiskerTensorLeft x (MC.assocUnitIso y a b)).inv
      (MC.assocUnitIso (MC.tensorObj x y) a b) (MC.assocCounitIso (MC.tensorObj x y) a b)
      (MC.whiskerTensorRight (MC.assocUnitIso x a b) y)
      (MC.whiskerTensorRight (MC.assocCounitIso x a b).symm y)
      (MC.whiskerTensorLeft x (MC.assocUnitIso a b y)).hom
      (MC.whiskerTensorLeft x (MC.assocCounitIso a b y).symm).inv
      (MC.assocAdjunction a b (MC.tensorObj x y)).left_triangle
      (MC.assocAdjunction (MC.tensorObj x y) a b).left_triangle
      (triangle_tensorRight x a b y) (triangle_tensorLeft x a b y)
      (MC.pentagonator.app x a b y).hom
      (whiskerRightIso (MC.tensorHomIso (MC.tensorIdIso x a).symm (Iso.refl _)) _ ≪≫
        MC.assocNat (𝟙 x) (𝟙 a) (k.app y)).inv
      (MC.assocNat (h.app x) (𝟙 b) (𝟙 y) ≪≫
        whiskerLeftIso _ (MC.tensorHomIso (Iso.refl _) (MC.tensorIdIso b y))).hom
      (MC.tensorInterchange (h.app x) (k.app y)).hom (MC.pentagonator.leftMate a x b y)
      (MC.assocInvNat (𝟙 a) (𝟙 x) (k.app y) ≪≫
        whiskerLeftIso _ (MC.tensorHomIso (MC.tensorIdIso a x) (Iso.refl _))).inv
      (MC.assocNat (𝟙 a) (k.app x) (𝟙 y)).hom (MC.pentagonator.rightMate x a y b)
      (MC.assocNat (𝟙 x) (h.app y) (𝟙 b)).inv
      (whiskerRightIso (MC.tensorHomIso (Iso.refl _) (MC.tensorIdIso y b).symm) _ ≪≫
        MC.assocInvNat (h.app x) (𝟙 y) (𝟙 b)).hom
      (MC.pentagonator.conjApp a x y b).inv (MC.tensorRightIso3 (h.monoidality x y).symm b).hom
      (MC.whiskerTensorRight (MC.assocCounitIso a x y).symm b).inv
      (MC.tensorLeftIso3 a (k.monoidality x y).symm).hom
      (MC.whiskerTensorLeft a (MC.assocUnitIso x y b)).inv
      (middleAssociators MC.pentagonator x y).hom (middleAssociators_hom a b x y) rfl rfl rfl
      (tensorRightIso3_hexagonCell h.app k.app x y) (tensorLeftIso3_hexagonCell h.app k.app x y)))

end FurtherProofs.EmergentFermions
