/-
The vertices near a vertex of a space with barycentric weights.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic
import Canon.SimplicialComplex.SingularManifold
import Canon.SimplicialComplex.StarLink

/-!
# The star of a vertex

The proofs about triangulated 3-manifolds use the finite set of the vertices that lie on a common
simplex with a vertex `v`.  These are the vertices of the official star of `v` in the simplicial
complex of the triangulation.

## Main results

* `Published2.Links.BarycentricWeights.coe_nbr`: the sets agree for all vertices.
* `Published2.Links.BarycentricWeights.nbr_eq_empty`: an index that is no vertex has the empty set.
-/

open Manifold3

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} (W : Weights M V)

private theorem mem_nbr {u v : V} : u ∈ W.nbr v ↔ ∃ s ∈ W.faces, v ∈ s ∧ u ∈ s := by
  classical
  refine ⟨fun hu => ?_, fun ⟨s, hs, hv, hu⟩ => Weights.subset_nbr hs hv hu⟩
  obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.1 hu
  obtain ⟨hs, hv⟩ := (W.finite_star v).mem_toFinset.1 hs
  exact ⟨s, hs, hv, hu⟩

/-- **The star of a vertex.**  For every vertex `v` the set of the proofs is the set of vertices of
the official star of the simplex `{v}`. -/
theorem coe_nbr {v : V} (h : {v} ∈ W.faces) :
    (W.nbr v : Set V) = ((complex W).simplexStar ⟨{v}, h⟩).vertices := by
  ext u
  rw [Finset.mem_coe, mem_nbr]
  exact ⟨fun ⟨s, hs, hv, hu⟩ => ⟨Finset.singleton_nonempty u, s, hs,
      Finset.singleton_subset_iff.2 hv, Finset.singleton_subset_iff.2 hu⟩,
    fun ⟨_, s, hs, hv, hu⟩ => ⟨s, hs, Finset.singleton_subset_iff.1 hv,
      Finset.singleton_subset_iff.1 hu⟩⟩

/-- For an index that is no vertex of the complex the set of the proofs is empty. -/
theorem nbr_eq_empty {v : V} (h : {v} ∉ W.faces) : W.nbr v = ∅ :=
  Finset.eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨s, hs, hv, -⟩ := (mem_nbr W).1 hu
    exact h (W.mono s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))

end Published2.Links.BarycentricWeights
