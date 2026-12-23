/-
Connected pieces off the upper graph of a pair between two ends.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The complement of the upper graph is connected

The points of the interior whose orbits come from a zero of index two or three form the upper
graph.  When the branches of the opposite pair come from below it is closed, and it lies on
finitely many orbits.  So in every component of a sublevel set the interior without it stays
connected, and the set of the points below a height off it and off the top end becomes connected
once the bottom end is collapsed, if every component of that sublevel set reaches that end.

## Main definitions

* `Sutured.EndFlow.highSet ι v φ`: the upper graph.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Sutured.EndFlow

/-- A subset that is dense in a preconnected set and near each of its points preconnected is
preconnected. -/
theorem isPreconnected_of_dense_of_locally {Z : Type*} [TopologicalSpace Z] {C G : Set Z}
    (hC : IsPreconnected C) (hGC : G ⊆ C) (hCG : C ⊆ closure G)
    (hloc : ∀ z ∈ C, ∃ N ∈ 𝓝 z, IsPreconnected (N ∩ G)) : IsPreconnected G := by
  intro U V hU hV hcov hnU hnV
  by_contra hne
  obtain ⟨z, hzC, hzU, hzV⟩ := isPreconnected_closed_iff.1 hC (closure (G ∩ U)) (closure (G ∩ V))
    isClosed_closure isClosed_closure
    (by rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hcov]; exact hCG)
    (hnU.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
    (hnV.mono fun y hy => ⟨hGC hy.1, subset_closure hy⟩)
  obtain ⟨N, hN, hNG⟩ := hloc z hzC
  obtain ⟨y, ⟨-, hyG⟩, hy⟩ := hNG U V hU hV (fun w hw => hcov hw.2)
    (by obtain ⟨w, hw, hwG, hwU⟩ := mem_closure_iff_nhds.1 hzU N hN
        exact ⟨w, ⟨hw, hwG⟩, hwU⟩)
    (by obtain ⟨w, hw, hwG, hwV⟩ := mem_closure_iff_nhds.1 hzV N hN
        exact ⟨w, ⟨hw, hwG⟩, hwV⟩)
  exact hne ⟨y, hyG, hy⟩

end FurtherProofs.RationalSurgery.Sutured.EndFlow
