/-
The barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Subdivision
import Canon.Published2.GluingFlag.Subdivision

/-!
# The barycentric subdivision of a gluing of tetrahedra

The proofs subdivide a gluing by `TetrahedralGluing.subdivision`, whose tetrahedra are the pairs of
a tetrahedron and an ordering of its vertices.  Officially these pairs are the flags, and the
subdivision is `Published2.GluingFlag.barycentricSubdivision`.

## Main results

* `Published2.Links.GluingCells.subdivision_eq`: the two subdivisions are equal.
-/

namespace Published2.Links.GluingCells

universe u

variable {τ : Type u} (K : TetrahedralGluing τ)

/-- The neighbour of a flag across a triangle is its image under the official involution. -/
theorem flagStep_eq (j : Fin 4) : K.flagStep j = GluingFlag.adjacent K j := rfl

/-- **The barycentric subdivisions are equal**, for every gluing of tetrahedra. -/
theorem subdivision_eq : K.subdivision = GluingFlag.barycentricSubdivision K := rfl

end Published2.Links.GluingCells
