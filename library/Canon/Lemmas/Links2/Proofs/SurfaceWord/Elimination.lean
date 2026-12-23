/-
The elimination of a generator in the presentations of surface groups.
-/
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Elimination
import Canon.Published2.TietzeElimination

/-!
# The elimination of a generator

The proofs give the substitution of a word for a generator by its values on the generators.  The
official version is the homomorphism of free groups with these values.

## Main results

* `Published2.Links.SurfaceWord.eliminate_of`: the values on the generators.
-/

namespace Published2.Links.SurfaceWord

/-- The official elimination of the generator `a` by the word `T` has on every generator the value
`Port.SurfaceWord.eliminate a T` of the proofs. -/
theorem eliminate_of {α : Type*} [DecidableEq α] (a : α) (T : FreeGroup {x : α // x ≠ a}) (x : α) :
    Tietze.eliminate a T (FreeGroup.of x) = Port.SurfaceWord.eliminate a T x :=
  FreeGroup.lift_apply_of

end Published2.Links.SurfaceWord
