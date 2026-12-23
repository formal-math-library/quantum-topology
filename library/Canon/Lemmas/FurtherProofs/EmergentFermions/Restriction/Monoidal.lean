/-
The marked objects of a restriction form a monoidal bicategory.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Basic

/-!
# The tensor product of marked objects

The marked objects of a restriction of a monoidal bicategory `C` form a monoidal bicategory. Its
structure 1-morphisms and cells are those of `C`, so its laws are laws of `C`.

* `FurtherProofs.EmergentFermions.Restriction.monoidal`: the monoidal bicategory.
-/

universe x w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- Two 1-morphisms below, as one of pairs. -/
abbrev pair {X X' Y Y' : R.Obj} (f : X ⟶ X') (g : Y ⟶ Y') : (X.obj, Y.obj) ⟶ (X'.obj, Y'.obj) :=
  Hom.hom f ×ₘ Hom.hom g

/-- Two 2-morphisms below, as one of pairs. -/
abbrev pair₂ {X X' Y Y' : R.Obj} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g') :
    pair f g ⟶ pair f' g' :=
  Cell.val η ×ₘ Cell.val θ

variable (R)

/-- The tensor product of marked objects. -/
def tensor : R.Obj × R.Obj ⥤ᵖ R.Obj where
  obj X := ⟨MC.tensorObj X.1.obj X.2.obj, R.tensorMark X.1.mark X.2.mark⟩
  map f := ⟨MC.tensorHom (Hom.hom f.1) (Hom.hom f.2), R.tensor_mem f.1.mem f.2.mem⟩
  map₂ η := ⟨MC.tensor.map₂ (pair₂ η.1 η.2)⟩
  map₂_id f :=
    Cell.ext (MC.tensor.map₂_id (pair f.1 f.2))
  map₂_comp η θ :=
    Cell.ext (MC.tensor.map₂_comp (pair₂ η.1 η.2) (pair₂ θ.1 θ.2))
  mapId X := iso (MC.tensor.mapId (X.1.obj, X.2.obj))
  mapComp f g := iso (MC.tensor.mapComp (pair f.1 f.2) (pair g.1 g.2))
  map₂_whisker_left f _ _ η :=
    Cell.ext (MC.tensor.map₂_whisker_left (pair f.1 f.2) (pair₂ η.1 η.2))
  map₂_whisker_right η h :=
    Cell.ext (MC.tensor.map₂_whisker_right (pair₂ η.1 η.2) (pair h.1 h.2))
  map₂_associator f g h := Cell.ext
    (MC.tensor.map₂_associator (pair f.1 f.2) (pair g.1 g.2) (pair h.1 h.2))
  map₂_left_unitor f :=
    Cell.ext (MC.tensor.map₂_left_unitor (pair f.1 f.2))
  map₂_right_unitor f :=
    Cell.ext (MC.tensor.map₂_right_unitor (pair f.1 f.2))

variable {R}

/-- Three 1-morphisms below, as one of triples. -/
abbrev triple {X X' Y Y' Z Z' : R.Obj} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((X.obj, Y.obj), Z.obj) ⟶ ((X'.obj, Y'.obj), Z'.obj) :=
  pair f g ×ₘ Hom.hom h

/-- Three 2-morphisms below, as one of triples. -/
abbrev triple₂ {X X' Y Y' Z Z' : R.Obj} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'}
    (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') : triple f g h ⟶ triple f' g' h' :=
  pair₂ η θ ×ₘ Cell.val ι

variable (R)

/-- The associator of marked objects. -/
def assocHom : tensorLeftAssoc R.tensor ⟶ tensorRightAssoc R.tensor where
  app X := ⟨MC.assocApp X.1.1.obj X.1.2.obj X.2.obj, R.assoc_mem X.1.1.mark X.1.2.mark X.2.mark⟩
  naturality f := iso (MC.assocNat (Hom.hom f.1.1) (Hom.hom f.1.2) (Hom.hom f.2))
  naturality_naturality η :=
    Cell.ext (MC.associator.hom.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X :=
    Cell.ext (MC.associator.hom.naturality_id ((X.1.1.obj, X.1.2.obj), X.2.obj))
  naturality_comp f g := Cell.ext
    (MC.associator.hom.naturality_comp (triple f.1.1 f.1.2 f.2) (triple g.1.1 g.1.2 g.2))

/-- The inverse associator of marked objects. -/
def assocInv : tensorRightAssoc R.tensor ⟶ tensorLeftAssoc R.tensor where
  app X := ⟨MC.assocInvApp X.1.1.obj X.1.2.obj X.2.obj,
    R.assocInv_mem X.1.1.mark X.1.2.mark X.2.mark⟩
  naturality f := iso (MC.assocInvNat (Hom.hom f.1.1) (Hom.hom f.1.2) (Hom.hom f.2))
  naturality_naturality η :=
    Cell.ext (MC.associator.inv.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X :=
    Cell.ext (MC.associator.inv.naturality_id ((X.1.1.obj, X.1.2.obj), X.2.obj))
  naturality_comp f g := Cell.ext
    (MC.associator.inv.naturality_comp (triple f.1.1 f.1.2 f.2) (triple g.1.1 g.1.2 g.2))

/-- The tensor product of marked objects with its associator. -/
def tensorAssociator : TensorAssociator R.Obj where
  tensor := R.tensor
  associator :=
    { hom := R.assocHom
      inv := R.assocInv
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun X => iso (MC.assocUnitIso X.1.1.obj X.1.2.obj X.2.obj))
        (fun f => Cell.ext
          (MC.associator.unit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun X => iso (MC.assocCounitIso X.1.1.obj X.1.2.obj X.2.obj))
        (fun f => Cell.ext
          (MC.associator.counit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
        Cell.ext
          (MC.assocAdjunction X.1.1.obj X.1.2.obj X.2.obj).left_triangle) }

/-- The pentagonator of marked objects. -/
def pentagonator : Pentagonator R.tensorAssociator where
  app X Y Z W := iso (MC.pentagonator.app X.obj Y.obj Z.obj W.obj)
  naturality f g h l :=
    Cell.ext (MC.pentagonator.naturality (Hom.hom f) (Hom.hom g) (Hom.hom h) (Hom.hom l))

/-- The marked unit. -/
def unitObj : R.Obj := ⟨MC.tensorUnit.unit, R.unitMark⟩

/-- An equivalence below between marked objects. -/
def equivalence {X Y : R.Obj} (e : Bicategory.Equivalence X.obj Y.obj)
    (h : R.Mem X.mark Y.mark e.hom) (h' : R.Mem Y.mark X.mark e.inv) :
    Bicategory.Equivalence X Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  unit := iso e.unit
  counit := iso e.counit
  left_triangle := Iso.ext (Cell.ext (congrArg Iso.hom e.left_triangle))

/-- The left unitor of marked objects. -/
def left : Bicategory.Equivalence
    ((Bicategory.Prod.sectR R.unitObj R.Obj).toPseudofunctor.comp R.tensor)
    (Pseudofunctor.id R.Obj) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => R.equivalence (X := R.tensor.obj (R.unitObj, X)) (Y := X)
      (appEquivalence MC.tensorUnit.leftUnitor X.obj) (R.left_mem X.mark) (R.leftInv_mem X.mark))
    (fun f => iso (MC.tensorUnit.lNat (Hom.hom f)))
    (fun η => Cell.ext
      (MC.tensorUnit.leftUnitor.hom.naturality_naturality (Cell.val η)))
    (fun X => Cell.ext
      (MC.tensorUnit.leftUnitor.hom.naturality_id X.obj))
    (fun f g => Cell.ext
      (MC.tensorUnit.leftUnitor.hom.naturality_comp (Hom.hom f) (Hom.hom g)))

/-- The right unitor of marked objects. -/
def right : Bicategory.Equivalence
    ((Bicategory.Prod.sectL R.Obj R.unitObj).toPseudofunctor.comp R.tensor)
    (Pseudofunctor.id R.Obj) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => R.equivalence (X := R.tensor.obj (X, R.unitObj)) (Y := X)
      (appEquivalence MC.tensorUnit.rightUnitor X.obj) (R.right_mem X.mark)
      (R.rightInv_mem X.mark))
    (fun f => iso (MC.tensorUnit.rNat (Hom.hom f)))
    (fun η => Cell.ext
      (MC.tensorUnit.rightUnitor.hom.naturality_naturality (Cell.val η)))
    (fun X => Cell.ext
      (MC.tensorUnit.rightUnitor.hom.naturality_id X.obj))
    (fun f g => Cell.ext
      (MC.tensorUnit.rightUnitor.hom.naturality_comp (Hom.hom f) (Hom.hom g)))

/-- The unit of marked objects. -/
def tensorUnit : TensorUnit R.tensorAssociator := ⟨R.unitObj, R.left, R.right⟩

/-- The 2-unitors of marked objects. -/
def twoUnitors : TwoUnitors R.tensorUnit where
  lambda X Y := iso (MC.twoUnitors.lambda X.obj Y.obj)
  lambda_naturality f g :=
    Cell.ext (MC.twoUnitors.lambda_naturality (Hom.hom f) (Hom.hom g))
  mu X Y := iso (MC.twoUnitors.mu X.obj Y.obj)
  mu_naturality f g :=
    Cell.ext (MC.twoUnitors.mu_naturality (Hom.hom f) (Hom.hom g))
  rho X Y := iso (MC.twoUnitors.rho X.obj Y.obj)
  rho_naturality f g :=
    Cell.ext (MC.twoUnitors.rho_naturality (Hom.hom f) (Hom.hom g))

/-- **The monoidal bicategory of marked objects.** -/
def monoidal : MonoidalBicategory R.Obj where
  toTensorAssociator := R.tensorAssociator
  pentagonator := R.pentagonator
  associahedron X Y Z W V :=
    Cell.ext (MC.associahedron X.obj Y.obj Z.obj W.obj V.obj)
  tensorUnit := R.tensorUnit
  twoUnitors := R.twoUnitors
  unitPrism₂ X Y Z :=
    Cell.ext (MC.unitPrism₂ X.obj Y.obj Z.obj)
  unitPrism₃ X Y Z :=
    Cell.ext (MC.unitPrism₃ X.obj Y.obj Z.obj)

end FurtherProofs.EmergentFermions.Restriction
end
