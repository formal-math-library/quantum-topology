/-
Maps of n-uple simplicial spaces on morphisms of one dimension.
-/
import Canon.CobordismProgram.InvertibleTheories.Witnesses.PicardBasic
import Canon.Published2.NUple.Morphisms

/-!
# Maps of n-uple simplicial spaces on morphisms of one dimension

The proofs apply a map of n-uple simplicial spaces to the simplicial spaces of `j`-morphisms.  This
is the action of the official functor of `j`-morphisms.

## Main result

* `Published2.Links.NUple.cellLineMap_eq`
-/

open HigherCat

universe u

namespace Published2.Links.NUple

/-- **Maps on `j`-morphisms.**  The map of simplicial spaces of `j`-morphisms that the proofs take
for a map of n-uple simplicial spaces is its value under the official functor of `j`-morphisms, for
all `j` and `n`. -/
theorem cellLineMap_eq {n : ℕ} (j : ℕ) {X X' : NUpleSimplicialSpace.{u} n} (φ : X ⟶ X') :
    CobordismProgram.Picard.cellLineMap j φ = (Published2.NUple.morphisms j n).map φ :=
  rfl

end Published2.Links.NUple
