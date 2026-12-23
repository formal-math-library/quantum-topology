/-
The edges in three triangles.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Canon.Lemmas.Links2.PureComplex
import Canon.Published2.SimpleLink.Basic

/-!
# The edges in three triangles

The singular edges of a triangulated special polyhedron in a vector space are the triple edges of
its abstract complex.

## Main results

* `Published2.Links.SimpleLink.isSingularEdge_iff`: the two notions agree.
-/

namespace Published2.Links.SimpleLink

open Canon.GluingSpines Published2.SimpleLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- For every finite geometric complex, its singular edges are the edges of the underlying abstract
complex that lie in exactly three triangles. -/
theorem isSingularEdge_iff {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {e : Finset E} : IsSingularEdge hK e ↔ IsTripleEdge K.toPreAbstractSimplicialComplex e := by
  have h : {t ∈ PureComplex.facets K.toPreAbstractSimplicialComplex 2 | e ⊆ t} =
      (trianglesAt hK e : Set (Finset E)) := by
    ext t
    rw [Finset.mem_coe, mem_trianglesAt_iff]
    exact and_assoc
  rw [IsTripleEdge, h, Set.ncard_coe_finset]
  constructor
  · rintro ⟨-, he, h3⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (three_pos.trans_eq h3.symm)
    exact ⟨⟨⟨t, h.ge ht⟩, he⟩, h3⟩
  · exact fun ⟨he, h3⟩ => ⟨PureComplex.mem_faces_of_mem_ridges two_pos he, he.2, h3⟩

end Published2.Links.SimpleLink
