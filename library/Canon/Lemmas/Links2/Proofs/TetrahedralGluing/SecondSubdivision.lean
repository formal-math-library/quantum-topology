/-
The second barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Subdivision
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialGluing
import Canon.Published2.GluingFlag.SecondSubdivision

/-!
# The second barycentric subdivision of a gluing of tetrahedra

The proofs subdivide a gluing of tetrahedra twice to make it a simplicial complex.  This is the
official second barycentric subdivision.

## Main results

* `Published2.Links.GluingCells.secondSubdivision_eq`: the second subdivisions are equal.
-/

namespace Published2.Links.GluingCells

/-- **The second barycentric subdivision** of the proofs is the official one, for every gluing of
tetrahedra. -/
theorem secondSubdivision_eq {τ : Type} (K : TetrahedralGluing τ) :
    K.secondSubdivision = GluingFlag.secondSubdivision K :=
  rfl

end Published2.Links.GluingCells
