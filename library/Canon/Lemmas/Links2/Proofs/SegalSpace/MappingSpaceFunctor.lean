/-
The map of spaces of arrows induced by a map of simplicial spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreArrows
import Canon.Published2.SegalSpace.MappingSpaceFunctor

/-!
# The map of spaces of arrows induced by a map of simplicial spaces

## Main statement

* `Published2.Links.SegalSpace.mapSpaceMapOfEq_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.SegalSpace

open Published2.SegalSpace

/-- **The map of spaces of arrows** of the proofs, for a map of simplicial spaces and the images of
the two ends given by equations, is the value of the official functor `mappingSpace`. -/
theorem mapSpaceMapOfEq_eq {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z')
    {x y : (Z _⦋0⦌) _⦋0⦌} {x' y' : (Z' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') :
    FusionFieldTheory.Converse.mapSpaceMapOfEq φ hx hy = mappingSpace.map
      (CategoryOfElements.homMk (F := objectPairs) ⟨Z, x, y⟩ ⟨Z', x', y'⟩ φ (Prod.ext hx hy)) :=
  rfl

end Published2.Links.SegalSpace
