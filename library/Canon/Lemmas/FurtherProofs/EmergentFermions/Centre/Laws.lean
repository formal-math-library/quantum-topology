/-
The laws by which half-braided objects form a braided monoidal bicategory.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.BraidingCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws

/-!
# The laws of the Drinfeld centre

The Drinfeld centre of a monoidal bicategory `C` has the composite half-braidings as tensor
products, and its associators and braidings carry the cells `associatorCell` and `braidingCell`.
Which of their laws hold in every `C` is not asked here: `CentreLaws` collects those that are
proved for the endofunctors of a module 2-category and pass along monoidal equivalences.

* `FurtherProofs.EmergentFermions.CentreLaws`: the laws.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C]

/-- The laws by which the half-braided objects of a monoidal bicategory form a braided monoidal
bicategory. -/
structure CentreLaws (MC : MonoidalBicategory C) : Prop extends TensorLaws MC where
  exists_unit : Nonempty (CentreUnit MC)
  /-- Braidings are 1-morphisms of the centre. -/
  braiding {a b : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b) :
    CellMonoidal (tensorMonoidality MC.pentagonator h.monoidality g.monoidality)
      (tensorMonoidality MC.pentagonator g.monoidality h.monoidality)
      (braidingCell h.squares h.monoidality g.app)
  /-- The monoidality cells of half-braidings are 2-morphisms of the centre. -/
  cellCompatible_monoidality {a b c : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b)
    (l : TwoHalfBraiding MC c) :
    CellCompatible
      (compCell (associatorCell MC.pentagonator h.app g.app l.app)
        (compCell (braidingCell h.squares h.monoidality (tensorFamily g.app l.app))
          (associatorCell MC.pentagonator g.app l.app h.app)))
      (compCell (tensorCell (braidingCell h.squares h.monoidality g.app) (idCell l.app))
        (compCell (associatorCell MC.pentagonator g.app h.app l.app)
          (tensorCell (idCell g.app) (braidingCell h.squares h.monoidality l.app))))
      (h.monoidality b c).hom
  /-- The braiding of a tensor product is composed of those of its factors also as a 1-morphism of
  the centre; `γ` is the cell over an inverse associator. -/
  braidingCell_composite {a b c : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b)
    (l : TwoHalfBraiding MC c)
    (γ : CellOver MC.toTensorAssociator (tensorFamily h.app (tensorFamily l.app g.app))
      (tensorFamily (tensorFamily h.app l.app) g.app) (MC.assocInvApp a c b))
    (hγ : CellCompatible (idCell _)
      (compCell (associatorCell MC.pentagonator h.app l.app g.app) γ) (MC.assocUnitIso a c b).hom) :
    braidingCell (tensorFamilySquares h.squares g.squares)
        (tensorMonoidality MC.pentagonator h.monoidality g.monoidality) l.app =
      compCell (associatorCell MC.pentagonator h.app g.app l.app)
        (compCell (tensorCell (idCell h.app) (braidingCell g.squares g.monoidality l.app))
          (compCell γ (compCell
            (tensorCell (braidingCell h.squares h.monoidality l.app) (idCell g.app))
            (associatorCell MC.pentagonator l.app h.app g.app))))

end FurtherProofs.EmergentFermions
