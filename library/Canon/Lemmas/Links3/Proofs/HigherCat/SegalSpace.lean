import Canon.Bridge.Proofs.HigherCat.NFoldConverse

/-!
# Segal spaces

Two ways to write down the spaces and the squares of the Segal condition give the same Segal spaces.

## Main results

* `Published3.Links.SegalSpace.isSegalSpace_iff`
-/

universe u

open CategoryTheory

namespace Published3.Links.SegalSpace

/-- **The two notions of a Segal space agree**: both ask that the levels are Kan complexes and that
every level `m + l` is the homotopy fibre product of the levels `m` and `l` over the level `0`. -/
theorem isSegalSpace_iff (X : SimplicialObject SSet.{u}) :
    Canon.SimplicialSpace.IsSegalSpace X ↔ HigherCat.IsSegalSpace X :=
  ⟨HigherCat.Bridge.isSegalSpace_of_canon, HigherCat.Bridge.canon_isSegalSpace⟩

end Published3.Links.SegalSpace
