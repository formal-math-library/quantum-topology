/-
The interior directions of convex sets.
-/
import Canon.Published3.Analysis.InteriorDirections

/-!
# The interior directions of a convex set

For a convex set the interior directions at a point of its closure are the positive multiples of the
vectors that lead from the point to the interior.
-/

open Filter Topology

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul ℝ E]

/-- The interior directions of a convex set at a point of its closure are the vectors some positive
multiple of which leads to the interior. -/
theorem mem_interiorDirections_iff {R : Set E} (hR : Convex ℝ R) {p : E} (hp : p ∈ closure R)
    {v : E} : v ∈ interiorDirections R p ↔ ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior R := by
  refine ⟨fun h => ?_, fun ⟨t, ht, h⟩ => ?_⟩
  · obtain ⟨t, h, ht⟩ := (((show ∀ᶠ x : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 v, p + x.1 • x.2 ∈ R from h).curry).and
      self_mem_nhdsWithin).exists
    refine ⟨t, ht, mem_interior_iff_mem_nhds.2 ?_⟩
    have hc : Continuous fun w : E => t⁻¹ • (w - p) := by fun_prop
    have h0 : t⁻¹ • (p + t • v - p) = v := by
      rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt ht)]
    filter_upwards [(hc.tendsto' _ v h0).eventually h] with w hw
    rwa [smul_inv_smul₀ (ne_of_gt ht), add_sub_cancel] at hw
  · have hc : Continuous fun w : E => p + t • w := by fun_prop
    refine eventually_prod_iff.2 ⟨_, Ioc_mem_nhdsGT ht, _,
      hc.continuousAt.eventually (isOpen_interior.mem_nhds h), fun {s} hs {w} hw => ?_⟩
    have := hR.add_smul_mem_interior' hp hw (t := s / t) ⟨div_pos hs.1 ht, (div_le_one ht).2 hs.2⟩
    rw [smul_smul, div_mul_cancel₀ s ht.ne'] at this
    exact interior_subset this

end Published3
