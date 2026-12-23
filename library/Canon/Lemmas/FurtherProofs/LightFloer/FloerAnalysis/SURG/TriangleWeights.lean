/-
Lemmas of `TriangleWeights`, with lighter imports.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Weights of the coarse regions

The lemmas of `FloerAnalysis.SURG.TriangleWeights` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Surgery.infinite_of_isOpen'`
-/

open scoped Manifold Topology

open Set Filter Function Manifold

noncomputable section

namespace FloerAnalysis.Surgery

/-- A non-empty open subset of a surface is infinite. -/
theorem infinite_of_isOpen' {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {O : Set S}
    (hO : IsOpen O) {x : S} (hx : x ∈ O) : O.Infinite := by
  set e := chartAt ℂ x
  have hV : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))) ?_
    refine (e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))).preimage_mem_nhds ?_
    rw [e.left_inv (mem_chart_source ℂ x)]
    exact hO.mem_nhds hx
  exact ((infinite_of_mem_nhds (e x) hV).image (e.symm.injOn.mono inter_subset_left)).mono
    (image_subset_iff.2 inter_subset_right)

end FloerAnalysis.Surgery
