/-
The monoidal bicategory of half-braided objects.
-/
import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Laws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorProduct

/-!
# The monoidal bicategory of half-braided objects

Let `C` be a monoidal bicategory with `CentreLaws`. Its half-braided objects form a monoidal
bicategory, whose tensor products, associators and unitors are those of `C` with their cells, and
whose 2-cells are those of `C`: so all its laws are laws of `C`. The outer 2-unitors are
2-morphisms of the centre because the unit prisms determine them from the middle ones.

## Main definitions

* `FurtherProofs.EmergentFermions.CentreLaws.monoidal`: the monoidal bicategory.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FurtherNotions.UnitUnique (isEquivalence_assocApp isEquivalence_lApp isEquivalence_rApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- Composites of cells with an invertible part in the middle. -/
theorem core_assoc {D : Type*} [Category D] {a b c d e f : D} (u₁ : a ⟶ b) (u₂ : b ⟶ c)
    (u₃ : c ⟶ d) (u₄ : d ⟶ e) (u₅ : e ⟶ f) :
    (𝟙 _ ≫ u₁ ≫ u₂ ≫ u₃ ≫ 𝟙 _) ≫ u₄ ≫ 𝟙 _ ≫ u₅ = 𝟙 _ ≫ u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅ := by
  simp

namespace CentreLaws

variable (L : CentreLaws MC)

/-- A unit of the centre. -/
def centreUnit : CentreUnit MC := L.exists_unit.some

/-- The unit with its half-braiding. -/
def unitObj : HalfBraided MC := ⟨MC.tensorUnit.unit, L.centreUnit.braiding⟩

/-- The left unitor of half-braided objects. -/
def left : Bicategory.Equivalence
    ((Bicategory.Prod.sectR L.unitObj (HalfBraided MC)).toPseudofunctor.comp L.tensor)
    (Pseudofunctor.id (HalfBraided MC)) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => equivalenceOver (X := L.tensor.obj (L.unitObj, X)) (Y := X)
      (appEquivalence MC.tensorUnit.leftUnitor X.obj) (L.centreUnit.left X.braiding)
      (L.centreUnit.left_natural X.braiding) (L.centreUnit.left_monoidal X.braiding))
    (fun f => HalfBraided.isoMk (MC.tensorUnit.lNat (TwoHalfBraiding.Hom.hom f))
      (L.centreUnit.left_square f))
    (fun η => Subtype.ext (MC.tensorUnit.leftUnitor.hom.naturality_naturality η.1))
    (fun X => Subtype.ext (MC.tensorUnit.leftUnitor.hom.naturality_id X.obj))
    (fun f g => Subtype.ext (MC.tensorUnit.leftUnitor.hom.naturality_comp
      (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)))

/-- The right unitor of half-braided objects. -/
def right : Bicategory.Equivalence
    ((Bicategory.Prod.sectL (HalfBraided MC) L.unitObj).toPseudofunctor.comp L.tensor)
    (Pseudofunctor.id (HalfBraided MC)) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => equivalenceOver (X := L.tensor.obj (X, L.unitObj)) (Y := X)
      (appEquivalence MC.tensorUnit.rightUnitor X.obj) (L.centreUnit.right X.braiding)
      (L.centreUnit.right_natural X.braiding) (L.centreUnit.right_monoidal X.braiding))
    (fun f => HalfBraided.isoMk (MC.tensorUnit.rNat (TwoHalfBraiding.Hom.hom f))
      (L.centreUnit.right_square f))
    (fun η => Subtype.ext (MC.tensorUnit.rightUnitor.hom.naturality_naturality η.1))
    (fun X => Subtype.ext (MC.tensorUnit.rightUnitor.hom.naturality_id X.obj))
    (fun f g => Subtype.ext (MC.tensorUnit.rightUnitor.hom.naturality_comp
      (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)))

/-- The unit of half-braided objects. -/
def tensorUnit : TensorUnit L.tensorAssociator := ⟨L.unitObj, L.left, L.right⟩

/-- The middle 2-unitors of half-braided objects. -/
def muIso (X Y : HalfBraided MC) : L.tensorAssociator.tensorHom (L.tensorUnit.rApp X) (𝟙 Y) ≅
    L.tensorAssociator.assocApp X L.tensorUnit.unit Y ≫
      L.tensorAssociator.tensorHom (𝟙 X) (L.tensorUnit.lApp Y) :=
  HalfBraided.isoMk (MC.twoUnitors.mu X.obj Y.obj) (L.centreUnit.mu X.braiding Y.braiding)

/-- A left 2-unitor tensored with an object is a 2-morphism of the centre. -/
theorem core_lambda (A X Y : HalfBraided MC) : CellCompatible
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom (𝟙 A)
        (L.tensorAssociator.tensorHom (L.tensorUnit.lApp X) (𝟙 Y))))
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom (𝟙 A) (L.tensorAssociator.assocApp L.tensorUnit.unit X Y) ≫
      L.tensorAssociator.tensorHom (𝟙 A) (L.tensorUnit.lApp (L.tensorAssociator.tensorObj X Y))))
    (tensorator MC.tensor (𝟙 A.obj) (𝟙 A.obj) (MC.assocApp MC.tensorUnit.unit X.obj Y.obj)
        (MC.tensorUnit.lApp (MC.tensorObj X.obj Y.obj)) ≪≫
      MC.tensorHomIso (λ_ (𝟙 A.obj)) (MC.twoUnitors.leftApp X.obj Y.obj)).inv := by
  let P := L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp A L.tensorUnit.unit X) (𝟙 Y) ≫
    L.tensorAssociator.assocApp A (L.tensorAssociator.tensorObj L.tensorUnit.unit X) Y
  refine cellCompatible_of_whiskerLeft (p := TwoHalfBraiding.Hom.hom P)
    ((SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (isEquivalence_assocApp _ _ _)
      ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩).comp (isEquivalence_assocApp _ _ _))
    (TwoHalfBraiding.Hom.cell P) ?_
  exact cellCompatible_of_comp
    (f := P ≫ L.tensorAssociator.tensorHom (𝟙 A)
      (L.tensorAssociator.tensorHom (L.tensorUnit.lApp X) (𝟙 Y)))
    (g := P ≫ L.tensorAssociator.tensorHom (𝟙 A)
      (L.tensorAssociator.assocApp L.tensorUnit.unit X Y) ≫
      L.tensorAssociator.tensorHom (𝟙 A) (L.tensorUnit.lApp (L.tensorAssociator.tensorObj X Y)))
        (Iso.refl _)
    (Iso.refl ((L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp A L.tensorUnit.unit X)
      (𝟙 Y) ≫
          L.tensorAssociator.assocApp A (L.tensorAssociator.tensorObj L.tensorUnit.unit X) Y) ≫
            L.tensorAssociator.tensorHom (𝟙 A) (L.tensorAssociator.assocApp L.tensorUnit.unit X Y) ≫
        L.tensorAssociator.tensorHom (𝟙 A)
          (L.tensorUnit.lApp (L.tensorAssociator.tensorObj X Y))) ≪⊗≫
      whiskerRightIso (L.pentagonator.app A L.tensorUnit.unit X Y)
        (L.tensorAssociator.tensorHom (𝟙 A)
          (L.tensorUnit.lApp (L.tensorAssociator.tensorObj X Y))) ≪⊗≫
      whiskerLeftIso (L.tensorAssociator.assocApp
        (L.tensorAssociator.tensorObj A L.tensorUnit.unit) X Y)
          (L.muIso A (L.tensorAssociator.tensorObj X Y)).symm)
    (𝟙 ((L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp A L.tensorUnit.unit X) (𝟙 Y) ≫
      L.tensorAssociator.assocApp A (L.tensorAssociator.tensorObj L.tensorUnit.unit X) Y) ≫
          L.tensorAssociator.tensorHom (𝟙 A)
            (L.tensorAssociator.tensorHom (L.tensorUnit.lApp X) (𝟙 Y))) ⊗≫
      L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp A L.tensorUnit.unit X) (𝟙 Y) ◁
        (L.tensorAssociator.assocNat (𝟙 A) (L.tensorUnit.lApp X) (𝟙 Y)).inv ⊗≫
      (tensorator L.tensorAssociator.tensor (L.tensorAssociator.assocApp A L.tensorUnit.unit X)
        (L.tensorAssociator.tensorHom (𝟙 A) (L.tensorUnit.lApp X)) (𝟙 Y) (𝟙 Y) ≪≫
        L.tensorAssociator.tensorHomIso (L.muIso A X).symm (λ_ (𝟙 Y))).hom ▷
          L.tensorAssociator.assocApp A X Y ⊗≫
      (L.tensorAssociator.assocNat (L.tensorUnit.rApp A) (𝟙 X) (𝟙 Y)).hom ⊗≫
      L.tensorAssociator.assocApp (L.tensorAssociator.tensorObj A L.tensorUnit.unit) X Y ◁
        (L.tensorAssociator.tensorHomIso (Iso.refl (L.tensorUnit.rApp A))
          (L.tensorAssociator.tensorIdIso X Y)).hom ⊗≫ 𝟙 _)
    ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (MC.unitPrism₂ A.obj X.obj Y.obj)))

/-- Tensoring with the unit on the left reflects 2-morphisms of the centre. -/
theorem cellCompatible_of_leftUnit {X Y : HalfBraided MC} {f g : X ⟶ Y}
    {η : TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g}
    (h : CellCompatible (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom (𝟙 L.tensorUnit.unit) f))
      (TwoHalfBraiding.Hom.cell (L.tensorAssociator.tensorHom (𝟙 L.tensorUnit.unit) g))
      (MC.tensor.map₂ (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ η))) :
    CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) η := by
  refine cellCompatible_of_whiskerLeft (isEquivalence_lApp MC.tensorUnit X.obj)
    (TwoHalfBraiding.Hom.cell (L.tensorUnit.lApp X))
    (cellCompatible_of_comp (f := L.tensorUnit.lApp X ≫ f) (g := L.tensorUnit.lApp X ≫ g)
      (L.tensorUnit.lNat f) (L.tensorUnit.lNat g).symm
      ((⟨_, h⟩ : L.tensorAssociator.tensorHom (𝟙 L.tensorUnit.unit) f ⟶
        L.tensorAssociator.tensorHom (𝟙 L.tensorUnit.unit) g) ▷ L.tensorUnit.lApp Y) ?_)
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (MC.tensorUnit.lNat _)).2
    (MC.tensorUnit.leftUnitor.hom.naturality_naturality η).symm)

/-- The left 2-unitors are 2-morphisms of the centre. -/
theorem cellCompatible_lambda (X Y : HalfBraided MC) : CellCompatible
    (TwoHalfBraiding.Hom.cell (L.tensorAssociator.tensorHom (L.tensorUnit.lApp X) (𝟙 Y)))
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.assocApp L.tensorUnit.unit X Y ≫
        L.tensorUnit.lApp (L.tensorAssociator.tensorObj X Y)))
    (MC.twoUnitors.lambda X.obj Y.obj).hom := by
  refine L.cellCompatible_of_leftUnit (cellCompatible_of_comp (Iso.refl _)
    (L.tensorAssociator.tensorHomIso (λ_ (𝟙 L.tensorUnit.unit)).symm (Iso.refl _) ≪≫
      (tensorator L.tensorAssociator.tensor _ _ _ _).symm)
    ⟨_, L.core_lambda L.tensorUnit.unit X Y⟩ ?_)
  refine (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((MC.tensor.map₂_comp _ _).symm.trans (congrArg MC.tensor.map₂ ?_))))
  exact Prod.ext (Category.id_comp _) (Category.comp_id _)

/-- A right 2-unitor tensored with an object is a 2-morphism of the centre. -/
theorem core_rho (X Y A : HalfBraided MC) : CellCompatible
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp X Y L.tensorUnit.unit) (𝟙 A) ≫
      L.tensorAssociator.tensorHom (L.tensorAssociator.tensorHom (𝟙 X) (L.tensorUnit.rApp Y))
        (𝟙 A)))
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom (L.tensorUnit.rApp (L.tensorAssociator.tensorObj X Y)) (𝟙 A)))
    (tensorator MC.tensor (MC.assocApp X.obj Y.obj MC.tensorUnit.unit)
        (MC.tensorHom (𝟙 X.obj) (MC.tensorUnit.rApp Y.obj)) (𝟙 A.obj) (𝟙 A.obj) ≪≫
      MC.tensorHomIso (MC.twoUnitors.rightApp X.obj Y.obj) (λ_ (𝟙 A.obj))).hom := by
  refine cellCompatible_of_whiskerRight (L.assocEquivalence ((X, Y), A)) ?_
  refine cellCompatible_of_comp
    (f := (L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp X Y L.tensorUnit.unit) (𝟙 A) ≫
      L.tensorAssociator.tensorHom (L.tensorAssociator.tensorHom (𝟙 X) (L.tensorUnit.rApp Y))
        (𝟙 A)) ≫ L.tensorAssociator.assocApp X Y A)
    (g := L.tensorAssociator.tensorHom (L.tensorUnit.rApp (L.tensorAssociator.tensorObj X Y))
      (𝟙 A) ≫ L.tensorAssociator.assocApp X Y A)
    (Iso.refl _ ≪⊗≫ whiskerLeftIso
      (L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp X Y L.tensorUnit.unit) (𝟙 A))
      (L.tensorAssociator.assocNat (𝟙 X) (L.tensorUnit.rApp Y) (𝟙 A)).symm ≪⊗≫ Iso.refl _)
    (Iso.refl _ ≪⊗≫ whiskerRightIso (L.muIso (L.tensorAssociator.tensorObj X Y) A)
      (L.tensorAssociator.assocApp X Y A) ≪⊗≫
      whiskerLeftIso (L.tensorAssociator.assocApp
        (L.tensorAssociator.tensorObj X Y) L.tensorUnit.unit A)
        (whiskerRightIso (L.tensorAssociator.tensorHomIso (L.tensorAssociator.tensorIdIso X Y).symm
          (Iso.refl (L.tensorUnit.lApp A)))
          (L.tensorAssociator.assocApp X Y A) ≪≫
            L.tensorAssociator.assocNat (𝟙 X) (𝟙 Y) (L.tensorUnit.lApp A)) ≪⊗≫ Iso.refl _)
    ((L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp X Y L.tensorUnit.unit) (𝟙 A) ≫
      L.tensorAssociator.assocApp X (L.tensorAssociator.tensorObj Y L.tensorUnit.unit) A) ◁
        (tensorator L.tensorAssociator.tensor (𝟙 X) (𝟙 X)
          (L.tensorAssociator.assocApp Y L.tensorUnit.unit A)
            (L.tensorAssociator.tensorHom (𝟙 Y) (L.tensorUnit.lApp A)) ≪≫
          L.tensorAssociator.tensorHomIso (λ_ (𝟙 X)) (L.muIso Y A).symm).inv ⊗≫
      (L.pentagonator.app X Y L.tensorUnit.unit A).hom ▷
        L.tensorAssociator.tensorHom (𝟙 X)
          (L.tensorAssociator.tensorHom (𝟙 Y) (L.tensorUnit.lApp A)))
    ((core_assoc _ _ _ _ _).trans (MC.unitPrism₃ X.obj Y.obj A.obj).symm)

/-- Tensoring with the unit on the right reflects 2-morphisms of the centre. -/
theorem cellCompatible_of_rightUnit {X Y : HalfBraided MC} {f g : X ⟶ Y}
    {η : TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g}
    (h : CellCompatible (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.tensorHom f (𝟙 L.tensorUnit.unit)))
      (TwoHalfBraiding.Hom.cell (L.tensorAssociator.tensorHom g (𝟙 L.tensorUnit.unit)))
      (MC.tensor.map₂ (η ×ₘ 𝟙 (𝟙 MC.tensorUnit.unit)))) :
    CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) η := by
  refine cellCompatible_of_whiskerLeft (isEquivalence_rApp MC.tensorUnit X.obj)
    (TwoHalfBraiding.Hom.cell (L.tensorUnit.rApp X))
    (cellCompatible_of_comp (f := L.tensorUnit.rApp X ≫ f) (g := L.tensorUnit.rApp X ≫ g)
      (L.tensorUnit.rNat f) (L.tensorUnit.rNat g).symm
      ((⟨_, h⟩ : L.tensorAssociator.tensorHom f (𝟙 L.tensorUnit.unit) ⟶
        L.tensorAssociator.tensorHom g (𝟙 L.tensorUnit.unit)) ▷ L.tensorUnit.rApp Y) ?_)
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (MC.tensorUnit.rNat _)).2
    (MC.tensorUnit.rightUnitor.hom.naturality_naturality η).symm)

/-- The right 2-unitors are 2-morphisms of the centre. -/
theorem cellCompatible_rho (X Y : HalfBraided MC) : CellCompatible
    (TwoHalfBraiding.Hom.cell (L.tensorUnit.rApp (L.tensorAssociator.tensorObj X Y)))
    (TwoHalfBraiding.Hom.cell
      (L.tensorAssociator.assocApp X Y L.tensorUnit.unit ≫
        L.tensorAssociator.tensorHom (𝟙 X) (L.tensorUnit.rApp Y)))
    (MC.twoUnitors.rho X.obj Y.obj).hom := by
  refine CellCompatible.symm (e := (MC.twoUnitors.rho X.obj Y.obj).symm)
    (L.cellCompatible_of_rightUnit (cellCompatible_of_comp
      (tensorator L.tensorAssociator.tensor _ _ _ _ ≪≫
        L.tensorAssociator.tensorHomIso (Iso.refl _) (λ_ (𝟙 L.tensorUnit.unit)))
      (Iso.refl _) ⟨_, L.core_rho X Y L.tensorUnit.unit⟩ ?_))
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((MC.tensor.map₂_comp _ _).symm.trans (congrArg MC.tensor.map₂ ?_))))
  exact Prod.ext (Category.id_comp _) (Category.comp_id _)

/-- The 2-unitors of half-braided objects. -/
def twoUnitors : TwoUnitors L.tensorUnit where
  lambda X Y := HalfBraided.isoMk (MC.twoUnitors.lambda X.obj Y.obj)
    (L.cellCompatible_lambda X Y)
  lambda_naturality f g := Subtype.ext (MC.twoUnitors.lambda_naturality
    (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g))
  mu := L.muIso
  mu_naturality f g := Subtype.ext (MC.twoUnitors.mu_naturality
    (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g))
  rho X Y := HalfBraided.isoMk (MC.twoUnitors.rho X.obj Y.obj)
    (L.cellCompatible_rho X Y)
  rho_naturality f g := Subtype.ext (MC.twoUnitors.rho_naturality
    (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g))

/-- **The monoidal bicategory of half-braided objects.** -/
def monoidal : MonoidalBicategory (HalfBraided MC) where
  toTensorAssociator := L.tensorAssociator
  pentagonator := L.pentagonator
  associahedron X Y Z W V :=
    Subtype.ext (MC.associahedron X.obj Y.obj Z.obj W.obj V.obj)
  tensorUnit := L.tensorUnit
  twoUnitors := L.twoUnitors
  unitPrism₂ X Y Z := Subtype.ext (MC.unitPrism₂ X.obj Y.obj Z.obj)
  unitPrism₃ X Y Z := Subtype.ext (MC.unitPrism₃ X.obj Y.obj Z.obj)

end CentreLaws

end FurtherProofs.EmergentFermions
end
