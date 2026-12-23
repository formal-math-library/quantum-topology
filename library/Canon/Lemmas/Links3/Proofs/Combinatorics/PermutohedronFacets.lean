/-
The union of the facets of a permutohedron is its published boundary.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronBoundary
import Canon.Published3.Combinatorics.PermutohedronBoundary

/-!
# The facets of a permutohedron

The proofs on the Khovanov flow category take the union of the facets of the permutohedron on `S`
as a set of points of the permutohedron, the facet of `T` being the zeros of the slack of `T`.

## Main results

* `Published3.Links.PermutohedronFacets.image_facets`: this set is the boundary.
* `Published3.Links.PermutohedronFacets.mem_facets_iff`: the same, for a point of the permutohedron.
-/

open StatementNotions StatementNotions.KhovanovFlow

namespace Published3.Links.PermutohedronFacets

variable {ι : Type*} {S : Finset ι}

/-- A point of the permutohedron lies in the union of the facets exactly when it lies in the
boundary. -/
theorem mem_facets_iff {p : permutohedron S} :
    p ∈ facets S ↔ (p : ι → ℝ) ∈ permutohedronBoundary S := by
  simp only [facets, permutohedronBoundary, permutohedronFacet, slack, Set.mem_ofPred_eq,
    Set.mem_iUnion, sub_eq_zero, exists_prop, p.2, true_and, and_assoc, and_left_comm]

/-- The union of the facets is the boundary. -/
theorem image_facets (S : Finset ι) : Subtype.val '' facets S = permutohedronBoundary S := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_facets_iff.1 hp
  · intro hx
    obtain ⟨T, hT, h⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨⟨x, h.1⟩, mem_facets_iff.2 hx, rfl⟩

end Published3.Links.PermutohedronFacets
