/-
The tensor product of half-braided objects.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws

/-!
# The tensor product of half-braided objects

Over a monoidal bicategory with `TensorLaws` the half-braided objects have tensor products,
associators and pentagonators: those below, with their cells.

## Main definitions

* `FurtherProofs.EmergentFermions.TensorLaws.tensorAssociator`: the tensor product with its
  associator.
* `FurtherProofs.EmergentFermions.TensorLaws.pentagonator`: the pentagonator.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FurtherNotions.UnitUnique (isEquivalence_assocApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- Two 1-morphisms of the centre below, as one of pairs. -/
abbrev pair {X X' Y Y' : HalfBraided MC} (f : X ⟶ X') (g : Y ⟶ Y') :
    (X.obj, Y.obj) ⟶ (X'.obj, Y'.obj) :=
  TwoHalfBraiding.Hom.hom f ×ₘ TwoHalfBraiding.Hom.hom g

/-- Two 2-morphisms of the centre below, as one of pairs. -/
abbrev pair₂ {X X' Y Y' : HalfBraided MC} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f')
    (θ : g ⟶ g') : pair f g ⟶ pair f' g' :=
  η.1 ×ₘ θ.1

/-- Three 1-morphisms of the centre below, as one of triples. -/
abbrev triple {X X' Y Y' Z Z' : HalfBraided MC} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((X.obj, Y.obj), Z.obj) ⟶ ((X'.obj, Y'.obj), Z'.obj) :=
  pair f g ×ₘ TwoHalfBraiding.Hom.hom h

/-- Three 2-morphisms of the centre below, as one of triples. -/
abbrev triple₂ {X X' Y Y' Z Z' : HalfBraided MC} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'}
    (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') : triple f g h ⟶ triple f' g' h' :=
  pair₂ η θ ×ₘ ι.1

namespace TensorLaws

variable (L : TensorLaws MC)

/-- The tensor product of half-braided objects. -/
def tensor : HalfBraided MC × HalfBraided MC ⥤ᵖ HalfBraided MC where
  obj X := ⟨MC.tensorObj X.1.obj X.2.obj, L.tensorBraiding X.1.braiding X.2.braiding⟩
  map f := ⟨MC.tensorHom (TwoHalfBraiding.Hom.hom f.1) (TwoHalfBraiding.Hom.hom f.2),
    tensorCell (TwoHalfBraiding.Hom.cell f.1) (TwoHalfBraiding.Hom.cell f.2),
    cellNatural_tensorCell (TwoHalfBraiding.Hom.natural f.1) (TwoHalfBraiding.Hom.natural f.2),
    CellMonoidal.tensorCell MC.pentagonator (TwoHalfBraiding.Hom.monoidal f.1)
      (TwoHalfBraiding.Hom.monoidal f.2)⟩
  map₂ η := ⟨MC.tensor.map₂ (pair₂ η.1 η.2), cellCompatible_tensorCell η.1.2 η.2.2⟩
  map₂_id f := Subtype.ext (MC.tensor.map₂_id (pair f.1 f.2))
  map₂_comp η θ := Subtype.ext (MC.tensor.map₂_comp (pair₂ η.1 η.2) (pair₂ θ.1 θ.2))
  mapId X := HalfBraided.isoMk (MC.tensor.mapId (X.1.obj, X.2.obj))
    (cellCompatible_tensorCell_idCell X.1.braiding.app X.2.braiding.app)
  mapComp f g := HalfBraided.isoMk (MC.tensor.mapComp (pair f.1 f.2) (pair g.1 g.2))
    (CellCompatible.symm (e := tensorator MC.tensor _ _ _ _)
      (cellCompatible_compCell_tensorCell _ _ _ _))
  map₂_whisker_left f _ _ η :=
    Subtype.ext (MC.tensor.map₂_whisker_left (pair f.1 f.2) (pair₂ η.1 η.2))
  map₂_whisker_right η h :=
    Subtype.ext (MC.tensor.map₂_whisker_right (pair₂ η.1 η.2) (pair h.1 h.2))
  map₂_associator f g h :=
    Subtype.ext (MC.tensor.map₂_associator (pair f.1 f.2) (pair g.1 g.2) (pair h.1 h.2))
  map₂_left_unitor f := Subtype.ext (MC.tensor.map₂_left_unitor (pair f.1 f.2))
  map₂_right_unitor f := Subtype.ext (MC.tensor.map₂_right_unitor (pair f.1 f.2))

/-- The associator of half-braided objects. -/
def assocHom : tensorLeftAssoc L.tensor ⟶ tensorRightAssoc L.tensor where
  app X := ⟨MC.assocApp X.1.1.obj X.1.2.obj X.2.obj,
    associatorCell MC.pentagonator X.1.1.braiding.app X.1.2.braiding.app X.2.braiding.app,
    associatorCell_cellNatural MC.pentagonator _ _ _,
    L.associator X.1.1.braiding X.1.2.braiding X.2.braiding⟩
  naturality f := HalfBraided.isoMk (MC.assocNat (TwoHalfBraiding.Hom.hom f.1.1)
    (TwoHalfBraiding.Hom.hom f.1.2) (TwoHalfBraiding.Hom.hom f.2))
    (cellCompatible_assocNat MC.pentagonator _ _ _)
  naturality_naturality η := Subtype.ext
    (MC.associator.hom.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X := Subtype.ext
    (MC.associator.hom.naturality_id ((X.1.1.obj, X.1.2.obj), X.2.obj))
  naturality_comp f g := Subtype.ext
    (MC.associator.hom.naturality_comp (triple f.1.1 f.1.2 f.2) (triple g.1.1 g.1.2 g.2))

/-- The inverse associator at three half-braided objects, as an adjoint inverse. -/
def assocEquivalence (X : (HalfBraided MC × HalfBraided MC) × HalfBraided MC) :
    Bicategory.Equivalence ((tensorLeftAssoc L.tensor).obj X) ((tensorRightAssoc L.tensor).obj X) :=
  equivalenceOver (X := (tensorLeftAssoc L.tensor).obj X) (Y := (tensorRightAssoc L.tensor).obj X)
    (appEquivalence MC.associator ((X.1.1.obj, X.1.2.obj), X.2.obj))
    (TwoHalfBraiding.Hom.cell (L.assocHom.app X)) (TwoHalfBraiding.Hom.natural (L.assocHom.app X))
    (TwoHalfBraiding.Hom.monoidal (L.assocHom.app X))

/-- The inverse associator of half-braided objects. -/
def assocInv : tensorRightAssoc L.tensor ⟶ tensorLeftAssoc L.tensor where
  app X := (L.assocEquivalence X).inv
  naturality {X Y} f := HalfBraided.isoMk (MC.assocInvNat (TwoHalfBraiding.Hom.hom f.1.1)
    (TwoHalfBraiding.Hom.hom f.1.2) (TwoHalfBraiding.Hom.hom f.2))
    (cellCompatible_of_whiskerLeft (isEquivalence_assocApp _ _ _)
      (TwoHalfBraiding.Hom.cell (L.assocHom.app X))
      ((congrArg (CellCompatible _ _) (core_inverseSquare
        (MC.associator.unit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))).mpr
        ((α_ _ _ _).inv ≫ (L.assocHom.naturality f).inv ▷ (L.assocEquivalence Y).inv ≫
          (α_ _ _ _).hom ≫ (tensorLeftAssoc L.tensor).map f ◁ (L.assocEquivalence Y).unit.inv ≫
          (ρ_ _).hom ≫ (λ_ _).inv ≫ (L.assocEquivalence X).unit.hom ▷
            (tensorLeftAssoc L.tensor).map f ≫ (α_ _ _ _).hom).2))
  naturality_naturality η := Subtype.ext
    (MC.associator.inv.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X := Subtype.ext
    (MC.associator.inv.naturality_id ((X.1.1.obj, X.1.2.obj), X.2.obj))
  naturality_comp f g := Subtype.ext
    (MC.associator.inv.naturality_comp (triple f.1.1 f.1.2 f.2) (triple g.1.1 g.1.2 g.2))

/-- The tensor product of half-braided objects with its associator. -/
def tensorAssociator : TensorAssociator (HalfBraided MC) where
  tensor := L.tensor
  associator :=
    { hom := L.assocHom
      inv := L.assocInv
      unit := Pseudofunctor.StrongTrans.isoMk (fun X => (L.assocEquivalence X).unit)
        (fun f => Subtype.ext (MC.associator.unit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      counit := Pseudofunctor.StrongTrans.isoMk (fun X => (L.assocEquivalence X).counit)
        (fun f => Subtype.ext (MC.associator.counit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
        Subtype.ext (MC.assocAdjunction X.1.1.obj X.1.2.obj X.2.obj).left_triangle) }

/-- The pentagonator of half-braided objects. -/
def pentagonator : Pentagonator L.tensorAssociator where
  app X Y Z W := HalfBraided.isoMk (MC.pentagonator.app X.obj Y.obj Z.obj W.obj)
    (L.cellCompatible_pentagonator X.braiding Y.braiding Z.braiding W.braiding)
  naturality f g h l := Subtype.ext (MC.pentagonator.naturality (TwoHalfBraiding.Hom.hom f)
    (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom h) (TwoHalfBraiding.Hom.hom l))

end TensorLaws

end FurtherProofs.EmergentFermions
end
