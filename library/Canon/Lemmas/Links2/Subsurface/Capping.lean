/-
The frontier of a surface in the surface got by gluing discs to it.
-/
import Canon.Published2.Surface.Capping
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The frontier of a surface in its capped surface

When discs are glued to boundary circles of a surface `S`, the points of `S` on its frontier in the
capped surface are those of the capped circles.
-/

open Metric Set Topology

namespace Published2.Surface.IsCapping

variable {ι S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y} {D : ι → ℂ → Y}

/-- The frontier of a surface in its capped surface consists of the capped circles. -/
theorem preimage_frontier [T2Space Y] (h : IsCapping e D) :
    e ⁻¹' frontier (range e) = ⋃ i, cappedCircle e D i := by
  have hcompl : (range e)ᶜ = ⋃ i, D i '' ball 0 1 := by rw [h.range_eq, compl_compl]
  have hclosed : IsClosed (⋃ i, D i '' closedBall 0 1) := h.locallyFinite.isClosed_iUnion fun i =>
    ((isCompact_closedBall 0 1).image (h.isOpenEmbedding i).continuous).isClosed
  ext x
  rw [mem_preimage, frontier_eq_closure_inter_closure, hcompl, mem_inter_iff,
    and_iff_right (subset_closure (mem_range_self x)), mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 (closure_minimal (iUnion_mono fun i =>
      image_mono ball_subset_closedBall) hclosed hx)
    refine ⟨i, z, mem_sphere.2 (le_antisymm hz (le_of_not_gt fun hlt => ?_)), hzx⟩
    have hr := mem_range_self (f := e) x
    rw [h.range_eq] at hr
    exact hr (mem_iUnion.2 ⟨i, z, hlt, hzx⟩)
  · rintro ⟨i, z, hz, hzx⟩
    rw [← hzx]
    refine closure_mono (subset_iUnion _ i) (image_closure_subset_closure_image
      (h.isOpenEmbedding i).continuous (mem_image_of_mem _ ?_))
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hz

end Published2.Surface.IsCapping
