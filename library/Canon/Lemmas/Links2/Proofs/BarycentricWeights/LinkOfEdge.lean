/-
The link of an edge of a space with barycentric weights.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic
import Canon.SimplicialComplex.SingularManifold
import Canon.SimplicialComplex.StarLink
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.EdgeFan

/-!
# The link of an edge

The proofs about triangulated 3-manifolds use the set of the vertices that make a triangle with the
edge on `v` and `w`.  These are the vertices of the official link of the edge in the simplicial
complex of the triangulation.

## Main results

* `Published2.Links.BarycentricWeights.coe_linkOfEdge`: the sets agree for all edges.
* `Published2.Links.BarycentricWeights.coe_linkOfEdge_eq_link`: the sets agree for all pairs of
  vertices, with the link of a finite set of vertices.
-/

open Manifold3

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] (W : Weights M V)

/-- **The vertices round a pair of vertices.**  For all `v` and `w` the set of the proofs is the set
of vertices of the official link of the finite set `{v, w}`; both are empty if `v` and `w` are on no
edge. -/
theorem coe_linkOfEdge_eq_link (v w : V) :
    (W.linkOfEdge v w : Set V) = ((complex W).link {v, w}).vertices := by
  ext i
  have h : ({i} ∪ {v, w} : Finset V) = {v, w, i} := by
    ext
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [Finset.mem_coe, Weights.mem_linkOfEdge, ← h, ← and_assoc]
  refine ⟨fun hi => ⟨Finset.singleton_nonempty i, ?_, hi.2⟩, fun hi => ⟨?_, hi.2.2⟩⟩
  · simpa using hi.1
  · simpa using hi.2.1

/-- **The link of an edge.**  For every edge on the vertices `v` and `w`, and for a vertex `v = w`,
the set of the proofs is the set of vertices of the official link of the simplex `{v, w}`. -/
theorem coe_linkOfEdge {v w : V} (h : {v, w} ∈ W.faces) :
    (W.linkOfEdge v w : Set V) = ((complex W).simplexLink ⟨{v, w}, h⟩).vertices := by
  rw [coe_linkOfEdge_eq_link]
  ext i
  constructor
  · rintro ⟨hi, hd, hf⟩
    exact ⟨⟨hi, _, hf, Finset.subset_union_right, Finset.subset_union_left⟩, hd⟩
  · rintro ⟨⟨hi, u, hu, hvu, hiu⟩, hd⟩
    exact ⟨hi, hd, W.mono u hu _ (Finset.union_subset hiu hvu) (hi.mono Finset.subset_union_left)⟩

end Published2.Links.BarycentricWeights
