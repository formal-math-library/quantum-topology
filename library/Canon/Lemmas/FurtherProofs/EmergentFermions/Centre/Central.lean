/-
The forgetful central homomorphism from half-braided objects.
-/
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Braided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Forget

/-!
# The half-braided objects are the Drinfeld centre

The forgetful homomorphism from half-braided objects is central: the half-braiding of its value at
`X` is that of `X`, and its comparisons are identities.

## Main definitions and results

* `FurtherProofs.EmergentFermions.CentreLaws.central`: the forgetful central homomorphism.
* `FurtherProofs.EmergentFermions.CentreLaws.isDrinfeldCentre_central`: it is the Drinfeld centre.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- The cell over an identity is a unit square. -/
theorem idCell_reduces {a : C} (h : BraidFamily MC.toTensorAssociator a) (x : C) :
    Reduces (f := MC.tensorHom (𝟙 a) (𝟙 x) ≫ h x) (g := h x ≫ MC.tensorHom (𝟙 x) (𝟙 a))
      (idCell h x).hom ((λ_ (h x)).hom ≫ (ρ_ (h x)).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, Iso.symm_hom, idCell,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Category.assoc,
    Triv.iso_tensorHom_id]
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

/-- The naturality square of a half-braiding at an identity is a unit square. -/
theorem squares_id_reduces {a : C} (h : TwoHalfBraiding MC a) (x : C) :
    Reduces (f := MC.tensorHom (𝟙 a) (𝟙 x) ≫ h.app x) (g := h.app x ≫ MC.tensorHom (𝟙 x) (𝟙 a))
      (h.squares (𝟙 x)).hom ((λ_ (h.app x)).hom ≫ (ρ_ (h.app x)).inv) :=
  squares_id h x ▸ idCell_reduces h.app x

namespace CentreLaws

variable (L : CentreLaws MC)

theorem central_u_naturality {X Y X' Y' : HalfBraided MC} (f : X ⟶ X') (g : Y ⟶ Y') :
    MC.tensorHom (L.forget.map f) (L.forget.map g) ◁ (idNat (X'.braiding.app Y'.obj)).hom ≫
        (pasteNat (tensorComparisonNat L.forget.χ.hom f g)
          (L.forget.toPseudofunctor.mapSquare (L.braid.bNat f g))).hom =
      (pasteNat (crossSquare X.braiding.squares (TwoHalfBraiding.Hom.cell f) (L.forget.map g))
          (tensorComparisonNat L.forget.χ.hom g f)).hom ≫
        (idNat (X.braiding.app Y.obj)).hom ▷ L.forget.map (L.monoidal.tensorHom g f) :=
  SymBicatId.core_u (crossSquare X.braiding.squares (TwoHalfBraiding.Hom.cell f)
    (TwoHalfBraiding.Hom.hom g))

theorem central_hexagon₁ : RespectsFirstHexagon L.braided L.forget (fun X => X.braiding)
    (fun X Y => idNat (X.braiding.app Y.obj)) := by
  intro X Y Z
  refine SymBicatId.core_id_bha1
    (t₁ := MC.tensorHom (𝟙 (MC.tensorObj X.obj Y.obj)) (𝟙 Z.obj))
    (t₂ := MC.tensorHom (𝟙 Y.obj) (𝟙 (MC.tensorObj Z.obj X.obj)))
    (t₃ := MC.tensorHom (𝟙 X.obj) (𝟙 (MC.tensorObj Y.obj Z.obj)))
    (t₄ := MC.tensorHom (𝟙 (MC.tensorObj Y.obj Z.obj)) (𝟙 X.obj))
    (t₅ := MC.tensorHom (𝟙 (MC.tensorObj Y.obj X.obj)) (𝟙 Z.obj))
    (t₆ := MC.tensorHom (𝟙 Y.obj) (𝟙 (MC.tensorObj X.obj Z.obj)))
    (X.braiding.monoidality Y.obj Z.obj) _ ?_ (SymBicatId.omega X.obj Y.obj Z.obj)
    (SymBicatId.omega_reduces X.obj Y.obj Z.obj) (idNat _)
    (idNat_reduces _) (X.braiding.squares (𝟙 (MC.tensorObj Y.obj Z.obj)))
    (squares_id_reduces X.braiding (MC.tensorObj Y.obj Z.obj))
    (SymBicatId.omega Y.obj Z.obj X.obj) (SymBicatId.omega_reduces Y.obj Z.obj X.obj)
    _ ?_ _ ?_ (SymBicatId.omega Y.obj X.obj Z.obj) (SymBicatId.omega_reduces Y.obj X.obj Z.obj)
    _ ?_ _ ?_
  · change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (X.braiding.monoidality Y.obj Z.obj).inv ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = _
    simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
  · exact whiskerRight_trans_idNat_reduces _ (MC.tensor.map₂_id _)
  · exact tensorNat_reduces MC.toTensorAssociator (idNat (X.braiding.app Y.obj)).symm
      (Iso.refl (𝟙 Z.obj ≫ 𝟙 Z.obj)) (idNat_symm_reduces _) (refl_id_reduces Z.obj)
  · exact whiskerRight_trans_idNat_reduces _ (MC.tensor.map₂_id _)
  · exact tensorNat_reduces MC.toTensorAssociator (Iso.refl (𝟙 Y.obj ≫ 𝟙 Y.obj))
      (idNat (X.braiding.app Z.obj)).symm (refl_id_reduces Y.obj) (idNat_symm_reduces _)

theorem central_hexagon₂ : RespectsSecondHexagon L.braided L.forget (fun X => X.braiding)
    (fun X Y => idNat (X.braiding.app Y.obj))
    (fun X Y => idCell (tensorFamily X.braiding.app Y.braiding.app)) := by
  intro X Y Z
  refine SymBicatId.core_id_bha2
    (t₀ := MC.tensorHom (𝟙 X.obj) (𝟙 (MC.tensorObj Y.obj Z.obj)))
    (t₁ := MC.tensorHom (𝟙 X.obj) (𝟙 (MC.tensorObj Z.obj Y.obj)))
    (t₂ := MC.tensorHom (𝟙 (MC.tensorObj X.obj Z.obj)) (𝟙 Y.obj))
    (t₃ := MC.tensorHom (𝟙 (MC.tensorObj Z.obj X.obj)) (𝟙 Y.obj))
    (t₄ := MC.tensorHom (𝟙 (MC.tensorObj X.obj Y.obj)) (𝟙 Z.obj))
    (t₅ := MC.tensorHom (𝟙 Z.obj) (𝟙 (MC.tensorObj X.obj Y.obj)))
    (hexagonCell X.braiding.app Y.braiding.app Z.obj) _ ?_ _
    (SymBicatId.omegaStar_reduces (U := MC.tensorUnit) X.obj Y.obj Z.obj) _ (idNat_reduces _)
    _ (idCell_reduces (tensorFamily X.braiding.app Y.braiding.app) Z.obj) _
    (SymBicatId.omegaStar_reduces (U := MC.tensorUnit) Z.obj X.obj Y.obj)
    _ (whiskerRight_trans_idNat_reduces _ (MC.tensor.map₂_id _))
    _ (tensorNat_reduces MC.toTensorAssociator (q₁ := 𝟙 X.obj) (q₂ := 𝟙 (MC.tensorObj Y.obj Z.obj))
      _ _ (refl_id_reduces X.obj) (idNat_symm_reduces _))
    _ (SymBicatId.omegaStar_reduces (U := MC.tensorUnit) X.obj Z.obj Y.obj)
    _ (whiskerRight_trans_idNat_reduces _ (MC.tensor.map₂_id _))
    _ (tensorNat_reduces MC.toTensorAssociator (q₁ := 𝟙 (MC.tensorObj X.obj Z.obj)) (q₂ := 𝟙 Y.obj)
      _ _ (idNat_symm_reduces _) (refl_id_reduces Y.obj))
  change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (hexagonCell X.braiding.app Y.braiding.app Z.obj).inv ≫
    (𝟙 _ ≫ _ ◁ 𝟙 _) = _
  simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The cells of half-braided objects lift the forgetful homomorphism. -/
theorem liftLaws_forget : LiftLaws L.forget.toMonoidalHomomorphismData (fun X => X.braiding)
    (fun f => TwoHalfBraiding.Hom.cell f)
    (fun X Y => idCell (tensorFamily X.braiding.app Y.braiding.app)) where
  cell_natural f := TwoHalfBraiding.Hom.natural f
  cell_monoidal f := TwoHalfBraiding.Hom.monoidal f
  cell_map₂ η := η.2
  cell_id _ := CellCompatible.id _
  cell_comp _ _ := CellCompatible.id _
  tensorLift_natural X Y := TwoHalfBraiding.Hom.natural (𝟙 (L.tensor.obj (X, Y)))
  tensorLift_monoidal X Y := TwoHalfBraiding.Hom.monoidal (𝟙 (L.tensor.obj (X, Y)))
  tensorLift_square f g := ((ρ_ (L.tensor.map (f ×ₘ g))).hom ≫
    (λ_ (L.tensor.map (f ×ₘ g))).inv).2
  tensorLift_assoc X Y Z := (SymBicatId.omega (S := L.tensorAssociator) X Y Z).hom.2

/-- **The forgetful central homomorphism.** -/
def central : CentralHomomorphism L.braided MC where
  toMonoidalHomomorphism := L.forget
  halfBraiding X := X.braiding
  cell f := TwoHalfBraiding.Hom.cell f
  tensorLift X Y := idCell (tensorFamily X.braiding.app Y.braiding.app)
  __ := L.liftLaws_forget
  liftsUnit := L.liftLaws_forget.liftsUnit
  u X Y := idNat (X.braiding.app Y.obj)
  u_naturality f g := L.central_u_naturality f g
  u_comm X Y := ((ρ_ (L.braidApp X Y)).hom ≫ (λ_ (L.braidApp X Y)).inv).2
  hexagon₁ := L.central_hexagon₁
  hexagon₂ := L.central_hexagon₂

theorem isDrinfeldCentre_central : L.central.IsDrinfeldCentre where
  exists_equivalence a h := ⟨⟨a, h⟩, 𝟙 (⟨a, h⟩ : HalfBraided MC), Bicategory.Equivalence.id a, rfl⟩
  isEquivalence_lift X Y := inferInstanceAs (𝟭 (X ⟶ Y)).IsEquivalence

end CentreLaws

end FurtherProofs.EmergentFermions
end
