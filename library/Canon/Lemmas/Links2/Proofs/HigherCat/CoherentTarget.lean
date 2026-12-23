/-
Coherent transformations out of a fixed diagram as a functor.
-/
import Canon.CobordismProgram.InvertibleTheories.Proofs.PicardPart

/-!
# Coherent transformations out of a fixed diagram

The functor `CobordismProgram.coherentFunctor F` of the proofs has the official simplicial sets
`HigherCat.coherentNat F G` of homotopy coherent transformations as its values.  It acts on them by
composition in the target.

## Main results

* `Published2.Links.HigherCat.coherentFunctor_obj`: the values.
* `Published2.Links.HigherCat.coherentFunctor_map_apply`: the action of natural transformations.
-/

open CategoryTheory Simplicial

universe u

namespace Published2.Links.HigherCat

variable {D : Type} [SmallCategory D] (F : D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}}

/-- The value of the functor at a diagram `G` is the official simplicial set of homotopy coherent
transformations from `F` to `G`, for all diagrams `F` and `G`. -/
theorem coherentFunctor_obj (G : D ⥤ SSet.{u}) :
    (CobordismProgram.coherentFunctor F).obj G = _root_.HigherCat.coherentNat F G :=
  rfl

/-- A natural transformation `β` from `G` to `G'` sends a coherent transformation `φ` from `F` to
`G` to the one whose map for a chain `σ` of arrows is that of `φ` followed by `β` at the end of
`σ`. -/
theorem coherentFunctor_map_apply (β : G ⟶ G') {m : SimplexCategoryᵒᵖ}
    (φ : (_root_.HigherCat.coherentNat F G).obj m) (n : ℕ) (σ : ComposableArrows D n) :
    Subtype.val (((CobordismProgram.coherentFunctor F).map β).app m φ) n σ =
      φ.1 n σ ≫ β.app σ.right :=
  rfl

end Published2.Links.HigherCat
