import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Published3.HQFT.EdgeHolonomy

/-!
# The degrees of the edges of a triangulation

The state sums of the proofs colour each pair of vertices of a triangulation by a degree. On the
edges the degrees are the inverses of the official holonomies, and on all other pairs they are one.
-/

open HQFT.StateSum

namespace Published3.Links.EdgeDegree

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G] {M : Type*}
  [TopologicalSpace M]

open Classical in
/-- **The degree of a pair of vertices** is the inverse of the holonomy of the edge that leads from
the first to the second, and one if there is no edge between the two. -/
theorem edgeDegree_eq (φ : FundamentalGroup.Concat X x ≃* G) (T : TriangulationB M) (g : C(M, X))
    (δ : ∀ v, Path (g (T.vertex v)) x) (u v : Fin T.numVertices) :
    edgeDegree φ T g δ u v =
      if h : u < v ∧ {u, v} ∈ T.complex.faces then (edgeHolonomy φ T g δ ⟨(u, v), h⟩)⁻¹
      else if h : v < u ∧ {v, u} ∈ T.complex.faces then edgeHolonomy φ T g δ ⟨(v, u), h⟩
      else 1 := by
  by_cases hf : {u, v} ∈ T.complex.faces
  · have hf' : {v, u} ∈ T.complex.faces := by rwa [Finset.pair_comm]
    rcases lt_trichotomy u v with h | rfl | h
    · rw [dif_pos ⟨h, hf⟩, edgeDegree_of_mem φ T g δ hf]
      rfl
    · rw [dif_neg fun h => lt_irrefl _ h.1, dif_neg fun h => lt_irrefl _ h.1, edgeDegree_self]
    · rw [dif_neg fun h' => h.not_gt h'.1, dif_pos ⟨h, hf'⟩, edgeDegree_swap,
        edgeDegree_of_mem φ T g δ hf', inv_inv]
      rfl
  · rw [dif_neg fun h => hf h.2, dif_neg fun h => hf (by rw [Finset.pair_comm]; exact h.2),
      edgeDegree_of_notMem φ T g δ hf]

end Published3.Links.EdgeDegree
