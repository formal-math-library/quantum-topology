/-
Coherent transformations into a fixed diagram as a functor.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties

/-!
# Coherent transformations into a fixed diagram

The functor `HigherCat.Bridge.coherentNatFunctor G` of the proofs has the official simplicial sets
`HigherCat.coherentNat F G` of homotopy coherent transformations as its values.  It acts on them by
composition in the source.

## Main results

* `Published2.Links.HigherCat.coherentNatFunctor_obj`: the values.
* `Published2.Links.HigherCat.coherentNatFunctor_map_apply`: the action of natural transformations.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Published2.Links.HigherCat

variable {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u}) {F F' : D ⥤ SSet.{u}}

/-- The value of the functor at a diagram `F` is the official simplicial set of homotopy coherent
transformations from `F` to `G`, for all diagrams `F` and `G`. -/
theorem coherentNatFunctor_obj (F : D ⥤ SSet.{u}) :
    (HigherCat.Bridge.coherentNatFunctor G).obj (op F) = _root_.HigherCat.coherentNat F G :=
  rfl

/-- A natural transformation `α` from `F'` to `F` sends a coherent transformation `φ` from `F` to
`G` to the one whose map for a chain `σ` of arrows is that of `φ` after `α` at the start of `σ`. -/
theorem coherentNatFunctor_map_apply (α : F' ⟶ F) {m : SimplexCategoryᵒᵖ}
    (φ : (_root_.HigherCat.coherentNat F G).obj m) (n : ℕ) (σ : ComposableArrows D n) :
    Subtype.val (((HigherCat.Bridge.coherentNatFunctor G).map α.op).app m φ) n σ =
      α.app σ.left ▷ _ ≫ φ.1 n σ :=
  rfl

end Published2.Links.HigherCat
