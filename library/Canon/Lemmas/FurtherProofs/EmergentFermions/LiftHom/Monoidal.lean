import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal
import Mathlib.CategoryTheory.Category.ULift

/-!
# Monoidal bicategories with larger 1-morphisms

The 1-morphisms of a monoidal bicategory `M` may be taken in a larger universe. The objects, the
2-morphisms and all structure stay those of `M`, so every law is a law of `M`.

## Main definitions

* `FurtherProofs.EmergentFermions.LiftHom.Lifted M`: the bicategory.
* `FurtherProofs.EmergentFermions.LiftHom.monoidal`: the monoidal bicategory.
-/

universe v' w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.LiftHom

variable {M : Type u} [Bicategory.{w, v} M]

/-- The objects of `M`, with 1-morphisms in a larger universe. -/
def Lifted (M : Type u) : Type u :=
  ULiftHom.{v'} M

/-- The object below. -/
def Lifted.objDown (X : Lifted.{v'} M) : M :=
  ULiftHom.objDown X

/-- An object with larger 1-morphisms. -/
def Lifted.objUp (X : M) : Lifted.{v'} M :=
  ULiftHom.objUp X

/-- The 2-morphisms between two 1-morphisms in the larger universe. -/
@[ext]
structure Cell {a b : M} (f g : ULift.{v'} (a ⟶ b)) where
  /-- The 2-morphism below. -/
  val : f.down ⟶ g.down

local instance category (a b : M) : Category (ULift.{v'} (a ⟶ b)) where
  Hom f g := Cell f g
  id f := ⟨𝟙 f.down⟩
  comp η θ := ⟨η.val ≫ θ.val⟩
  id_comp η := Cell.ext (Category.id_comp η.val)
  comp_id η := Cell.ext (Category.comp_id η.val)
  assoc η θ ι := Cell.ext (Category.assoc η.val θ.val ι.val)

/-- An invertible 2-morphism below is one in the larger universe. -/
def iso {a b : M} {f g : ULift.{v'} (a ⟶ b)} (e : f.down ≅ g.down) : f ≅ g :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, Cell.ext e.hom_inv_id, Cell.ext e.inv_hom_id⟩

/-- A bicategory with its 1-morphisms in a larger universe. -/
instance bicategory : Bicategory.{w, max v v'} (Lifted.{v'} M) where
  Hom a b := ULift.{v'} (a.objDown ⟶ b.objDown)
  homCategory _ _ := category _ _
  id a := ⟨𝟙 a.objDown⟩
  comp f g := ⟨f.down ≫ g.down⟩
  whiskerLeft f _ _ η := ⟨f.down ◁ η.val⟩
  whiskerRight η h := ⟨η.val ▷ h.down⟩
  associator f g h := iso (α_ f.down g.down h.down)
  leftUnitor f := iso (λ_ f.down)
  rightUnitor f := iso (ρ_ f.down)
  whiskerLeft_id f g := Cell.ext (Bicategory.whiskerLeft_id f.down g.down)
  whiskerLeft_comp f _ _ _ η θ := Cell.ext (Bicategory.whiskerLeft_comp f.down η.val θ.val)
  id_whiskerLeft η := Cell.ext (Bicategory.id_whiskerLeft η.val)
  comp_whiskerLeft f g _ _ η := Cell.ext (Bicategory.comp_whiskerLeft f.down g.down η.val)
  id_whiskerRight f g := Cell.ext (Bicategory.id_whiskerRight f.down g.down)
  comp_whiskerRight η θ i := Cell.ext (Bicategory.comp_whiskerRight η.val θ.val i.down)
  whiskerRight_id η := Cell.ext (Bicategory.whiskerRight_id η.val)
  whiskerRight_comp η g h := Cell.ext (Bicategory.whiskerRight_comp η.val g.down h.down)
  whisker_assoc f _ _ η h := Cell.ext (Bicategory.whisker_assoc f.down η.val h.down)
  whisker_exchange η θ := Cell.ext (Bicategory.whisker_exchange η.val θ.val)
  pentagon f g h i := Cell.ext (Bicategory.pentagon f.down g.down h.down i.down)
  triangle f g := Cell.ext (Bicategory.triangle f.down g.down)

variable (MC : MonoidalBicategory M)

/-- Two 1-morphisms below, as one of pairs. -/
abbrev pair {X X' Y Y' : Lifted.{v'} M} (f : X ⟶ X') (g : Y ⟶ Y') :
    (X.objDown, Y.objDown) ⟶ (X'.objDown, Y'.objDown) :=
  ULift.down f ×ₘ ULift.down g

/-- Two 2-morphisms below, as one of pairs. -/
abbrev pair₂ {X X' Y Y' : Lifted.{v'} M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f')
    (θ : g ⟶ g') : pair f g ⟶ pair f' g' :=
  Cell.val η ×ₘ Cell.val θ

/-- The tensor product. -/
def tensor : Lifted.{v'} M × Lifted.{v'} M ⥤ᵖ Lifted.{v'} M where
  obj X := Lifted.objUp (MC.tensorObj X.1.objDown X.2.objDown)
  map f := ⟨MC.tensor.map (pair f.1 f.2)⟩
  map₂ η := ⟨MC.tensor.map₂ (pair₂ η.1 η.2)⟩
  map₂_id f := Cell.ext (MC.tensor.map₂_id (pair f.1 f.2))
  map₂_comp η θ := Cell.ext (MC.tensor.map₂_comp (pair₂ η.1 η.2) (pair₂ θ.1 θ.2))
  mapId X := iso (MC.tensor.mapId (X.1.objDown, X.2.objDown))
  mapComp f g := iso (MC.tensor.mapComp (pair f.1 f.2) (pair g.1 g.2))
  map₂_whisker_left f _ _ η :=
    Cell.ext (MC.tensor.map₂_whisker_left (pair f.1 f.2) (pair₂ η.1 η.2))
  map₂_whisker_right η h :=
    Cell.ext (MC.tensor.map₂_whisker_right (pair₂ η.1 η.2) (pair h.1 h.2))
  map₂_associator f g h :=
    Cell.ext (MC.tensor.map₂_associator (pair f.1 f.2) (pair g.1 g.2) (pair h.1 h.2))
  map₂_left_unitor f := Cell.ext (MC.tensor.map₂_left_unitor (pair f.1 f.2))
  map₂_right_unitor f := Cell.ext (MC.tensor.map₂_right_unitor (pair f.1 f.2))

/-- Three 1-morphisms below, as one of triples. -/
abbrev triple {X X' Y Y' Z Z' : Lifted.{v'} M} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((X.objDown, Y.objDown), Z.objDown) ⟶ ((X'.objDown, Y'.objDown), Z'.objDown) :=
  pair f g ×ₘ ULift.down h

/-- Three 2-morphisms below, as one of triples. -/
abbrev triple₂ {X X' Y Y' Z Z' : Lifted.{v'} M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'}
    (η : f ⟶ f') (θ : g ⟶ g') (ι : h ⟶ h') : triple f g h ⟶ triple f' g' h' :=
  pair₂ η θ ×ₘ Cell.val ι

/-- The associator. -/
def assocHom : tensorLeftAssoc (tensor.{v'} MC) ⟶ tensorRightAssoc (tensor.{v'} MC) where
  app X := ⟨MC.assocApp X.1.1.objDown X.1.2.objDown X.2.objDown⟩
  naturality f := iso (MC.assocNat f.1.1.down f.1.2.down f.2.down)
  naturality_naturality η :=
    Cell.ext (MC.associator.hom.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X :=
    Cell.ext (MC.associator.hom.naturality_id ((X.1.1.objDown, X.1.2.objDown), X.2.objDown))
  naturality_comp f g := Cell.ext (MC.associator.hom.naturality_comp (triple f.1.1 f.1.2 f.2)
    (triple g.1.1 g.1.2 g.2))

/-- The inverse associator. -/
def assocInv : tensorRightAssoc (tensor.{v'} MC) ⟶ tensorLeftAssoc (tensor.{v'} MC) where
  app X := ⟨MC.assocInvApp X.1.1.objDown X.1.2.objDown X.2.objDown⟩
  naturality f := iso (MC.assocInvNat f.1.1.down f.1.2.down f.2.down)
  naturality_naturality η :=
    Cell.ext (MC.associator.inv.naturality_naturality (triple₂ η.1.1 η.1.2 η.2))
  naturality_id X :=
    Cell.ext (MC.associator.inv.naturality_id ((X.1.1.objDown, X.1.2.objDown), X.2.objDown))
  naturality_comp f g := Cell.ext (MC.associator.inv.naturality_comp (triple f.1.1 f.1.2 f.2)
    (triple g.1.1 g.1.2 g.2))

/-- The tensor product with its associator. -/
def tensorAssociator : TensorAssociator (Lifted.{v'} M) where
  tensor := tensor MC
  associator :=
    { hom := assocHom MC
      inv := assocInv MC
      unit := Pseudofunctor.StrongTrans.isoMk
        (fun X => iso (MC.assocUnitIso X.1.1.objDown X.1.2.objDown X.2.objDown))
        (fun f => Cell.ext (MC.associator.unit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      counit := Pseudofunctor.StrongTrans.isoMk
        (fun X => iso (MC.assocCounitIso X.1.1.objDown X.1.2.objDown X.2.objDown))
        (fun f => Cell.ext (MC.associator.counit.hom.as.naturality (triple f.1.1 f.1.2 f.2)))
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X => Cell.ext
        (MC.assocAdjunction X.1.1.objDown X.1.2.objDown X.2.objDown).left_triangle) }

/-- The pentagonator. -/
def pentagonator : Pentagonator (tensorAssociator.{v'} MC) where
  app X Y Z W := iso (MC.pentagonator.app X.objDown Y.objDown Z.objDown W.objDown)
  naturality f g h l := Cell.ext (MC.pentagonator.naturality f.down g.down h.down l.down)

/-- An equivalence below. -/
def equivalence {X Y : Lifted.{v'} M} (e : Bicategory.Equivalence X.objDown Y.objDown) :
    Bicategory.Equivalence X Y where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  unit := iso e.unit
  counit := iso e.counit
  left_triangle := Iso.ext (Cell.ext (congrArg Iso.hom e.left_triangle))

/-- The left unitor. -/
def left : Bicategory.Equivalence
    ((Bicategory.Prod.sectR (Lifted.objUp MC.tensorUnit.unit)
      (Lifted.{v'} M)).toPseudofunctor.comp (tensor.{v'} MC)) (Pseudofunctor.id _) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => equivalence (appEquivalence MC.tensorUnit.leftUnitor X.objDown))
    (fun f => iso (MC.tensorUnit.lNat f.down))
    (fun η => Cell.ext (MC.tensorUnit.leftUnitor.hom.naturality_naturality (Cell.val η)))
    (fun X => Cell.ext (MC.tensorUnit.leftUnitor.hom.naturality_id X.objDown))
    (fun f g => Cell.ext (MC.tensorUnit.leftUnitor.hom.naturality_comp f.down g.down))

/-- The right unitor. -/
def right : Bicategory.Equivalence
    ((Bicategory.Prod.sectL (Lifted.{v'} M)
      (Lifted.objUp MC.tensorUnit.unit)).toPseudofunctor.comp (tensor.{v'} MC))
    (Pseudofunctor.id _) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => equivalence (appEquivalence MC.tensorUnit.rightUnitor X.objDown))
    (fun f => iso (MC.tensorUnit.rNat f.down))
    (fun η => Cell.ext (MC.tensorUnit.rightUnitor.hom.naturality_naturality (Cell.val η)))
    (fun X => Cell.ext (MC.tensorUnit.rightUnitor.hom.naturality_id X.objDown))
    (fun f g => Cell.ext (MC.tensorUnit.rightUnitor.hom.naturality_comp f.down g.down))

/-- The unit. -/
def tensorUnit : TensorUnit (tensorAssociator.{v'} MC) :=
  ⟨Lifted.objUp MC.tensorUnit.unit, left MC, right MC⟩

/-- The 2-unitors. -/
def twoUnitors : TwoUnitors (tensorUnit.{v'} MC) where
  lambda X Y := iso (MC.twoUnitors.lambda X.objDown Y.objDown)
  lambda_naturality f g := Cell.ext (MC.twoUnitors.lambda_naturality f.down g.down)
  mu X Y := iso (MC.twoUnitors.mu X.objDown Y.objDown)
  mu_naturality f g := Cell.ext (MC.twoUnitors.mu_naturality f.down g.down)
  rho X Y := iso (MC.twoUnitors.rho X.objDown Y.objDown)
  rho_naturality f g := Cell.ext (MC.twoUnitors.rho_naturality f.down g.down)

/-- **A monoidal bicategory with its 1-morphisms in a larger universe.** -/
def monoidal : MonoidalBicategory (Lifted.{v'} M) where
  toTensorAssociator := tensorAssociator MC
  pentagonator := pentagonator MC
  associahedron X Y Z W V :=
    Cell.ext (MC.associahedron X.objDown Y.objDown Z.objDown W.objDown V.objDown)
  tensorUnit := tensorUnit MC
  twoUnitors := twoUnitors MC
  unitPrism₂ X Y Z := Cell.ext (MC.unitPrism₂ X.objDown Y.objDown Z.objDown)
  unitPrism₃ X Y Z := Cell.ext (MC.unitPrism₃ X.objDown Y.objDown Z.objDown)

end FurtherProofs.EmergentFermions.LiftHom
end
