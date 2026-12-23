/-
The laws by which half-braided objects have tensor products and a unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.TensorMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorBraid

/-!
# The laws of the tensor product of half-braided objects

In the Drinfeld centre of a monoidal bicategory tensor products carry the composite half-braidings
and associators the cells `associatorCell`.  Which of their laws hold in every monoidal bicategory
is not asked here: `TensorLaws` and `CentreUnit` collect those that are proved for the endofunctors
of a module 2-category and pass along monoidal equivalences.

## Main definitions

* `FurtherProofs.EmergentFermions.TensorLaws`: the laws of the tensor product.
* `FurtherProofs.EmergentFermions.TensorLaws.tensorBraiding`: the composite half-braiding of a
  tensor product.
* `FurtherProofs.EmergentFermions.CentreUnit`: a half-braiding of the unit object with cells over
  the unitors.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- The laws by which the half-braided objects of a monoidal bicategory have tensor products and
associators. -/
structure TensorLaws (MC : MonoidalBicategory C) : Prop where
  /-- Composite half-braidings are coherent at three objects. -/
  cocycle {a b : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b) (x y z : C) :
    cocycleA MC.pentagonator (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality MC.pentagonator h.monoidality g.monoidality) x y z =
      cocycleB MC.pentagonator
        (tensorMonoidality MC.pentagonator h.monoidality g.monoidality) x y z
  /-- Associators are 1-morphisms of the centre. -/
  associator {a b c : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b)
    (l : TwoHalfBraiding MC c) :
    CellMonoidal
      (tensorMonoidality MC.pentagonator
        (tensorMonoidality MC.pentagonator h.monoidality g.monoidality) l.monoidality)
      (tensorMonoidality MC.pentagonator h.monoidality
        (tensorMonoidality MC.pentagonator g.monoidality l.monoidality))
      (associatorCell MC.pentagonator h.app g.app l.app)
  /-- Pentagonators are 2-morphisms of the centre. -/
  cellCompatible_pentagonator {a b c d : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b)
    (l : TwoHalfBraiding MC c) (m : TwoHalfBraiding MC d) :
    CellCompatible
      (compCell (tensorCell (associatorCell MC.pentagonator h.app g.app l.app) (idCell m.app))
        (compCell (associatorCell MC.pentagonator h.app (tensorFamily g.app l.app) m.app)
          (tensorCell (idCell h.app) (associatorCell MC.pentagonator g.app l.app m.app))))
      (compCell (associatorCell MC.pentagonator (tensorFamily h.app g.app) l.app m.app)
        (associatorCell MC.pentagonator h.app g.app (tensorFamily l.app m.app)))
      (MC.pentagonator.app a b c d).hom

variable {MC : MonoidalBicategory C}

/-- The composite half-braiding of a tensor product. -/
def TensorLaws.tensorBraiding (L : TensorLaws MC) {a b : C} (h : TwoHalfBraiding MC a)
    (g : TwoHalfBraiding MC b) : TwoHalfBraiding MC (MC.tensorObj a b) where
  braid := tensorBraid h g
  isEquivalence := isPseudonaturalEquivalence_tensorBraid h g
  monoidality := tensorMonoidality MC.pentagonator h.monoidality g.monoidality
  monoidality_naturality := fun f f' => TwoHalfBraiding.tensorMonoidality_naturality h g f f'
  cocycle := L.cocycle h g

variable (MC) in
/-- A half-braiding of the unit object for which both unitors and the middle 2-unitors are cells of
the centre. -/
structure CentreUnit where
  /-- The half-braiding of the unit object. -/
  braiding : TwoHalfBraiding MC MC.tensorUnit.unit
  /-- The cells over left unitors. -/
  left {a : C} (g : TwoHalfBraiding MC a) : CellOver MC.toTensorAssociator
    (tensorFamily braiding.app g.app) g.app (MC.tensorUnit.lApp a)
  left_natural {a : C} (g : TwoHalfBraiding MC a) :
    CellNatural (tensorFamilySquares braiding.squares g.squares) g.squares (left g)
  left_monoidal {a : C} (g : TwoHalfBraiding MC a) : CellMonoidal
    (tensorMonoidality MC.pentagonator braiding.monoidality g.monoidality) g.monoidality (left g)
  /-- The naturality squares of left unitors are 2-morphisms of the centre. -/
  left_square {a a' : C} {g : TwoHalfBraiding MC a} {g' : TwoHalfBraiding MC a'}
    (f : TwoHalfBraiding.Hom g g') :
    CellCompatible (compCell (tensorCell (idCell braiding.app) f.cell) (left g'))
      (compCell (left g) f.cell) (MC.tensorUnit.lNat f.hom).hom
  /-- The cells over right unitors. -/
  right {a : C} (g : TwoHalfBraiding MC a) : CellOver MC.toTensorAssociator
    (tensorFamily g.app braiding.app) g.app (MC.tensorUnit.rApp a)
  right_natural {a : C} (g : TwoHalfBraiding MC a) :
    CellNatural (tensorFamilySquares g.squares braiding.squares) g.squares (right g)
  right_monoidal {a : C} (g : TwoHalfBraiding MC a) : CellMonoidal
    (tensorMonoidality MC.pentagonator g.monoidality braiding.monoidality) g.monoidality (right g)
  /-- The naturality squares of right unitors are 2-morphisms of the centre. -/
  right_square {a a' : C} {g : TwoHalfBraiding MC a} {g' : TwoHalfBraiding MC a'}
    (f : TwoHalfBraiding.Hom g g') :
    CellCompatible (compCell (tensorCell f.cell (idCell braiding.app)) (right g'))
      (compCell (right g) f.cell) (MC.tensorUnit.rNat f.hom).hom
  /-- The middle 2-unitors are 2-morphisms of the centre. -/
  mu {a b : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b) :
    CellCompatible (tensorCell (right h) (idCell g.app))
      (compCell (associatorCell MC.pentagonator h.app braiding.app g.app)
        (tensorCell (idCell h.app) (left g))) (MC.twoUnitors.mu a b).hom

end FurtherProofs.EmergentFermions
end
