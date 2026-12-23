/-
The based subcomplexes of the proofs and the official Eilenberg subcomplexes.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.BasedMaps
import Canon.Published2.SimplicialSet.EilenbergSubcomplex

/-!
# Eilenberg subcomplexes

The subcomplex of the simplices that are constant at a vertex below a given dimension has two names.

## Main results

* `Published2.Links.SimplicialSet.basedSubcomplex_eq`: the two subcomplexes are equal.
-/

open CategoryTheory Simplicial

universe u

namespace Published2.Links.SimplicialSet

/-- The **based subcomplex** of the proofs is the official Eilenberg subcomplex, for every
simplicial set, vertex and dimension. -/
theorem basedSubcomplex_eq {K : SSet.{u}} (v : K _⦋0⦌) (d : ℕ) :
    FusionFieldTheory.basedSubcomplex v d = Published2.SimplicialSet.eilenbergSubcomplex K v d := by
  ext n x
  exact forall_congr' fun _ => forall_comm

end Published2.Links.SimplicialSet
