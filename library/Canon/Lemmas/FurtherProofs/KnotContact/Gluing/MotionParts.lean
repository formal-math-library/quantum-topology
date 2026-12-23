/-
The parts of motions of the half plane are bounded.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion

/-!
# The parts of motions

The parts of a motion are continuous and vanish off a compact set, so they are bounded.

## Main result

* `KnotContact.Gluing.Motion.IsMotion.exists_norm_part_le`: a bound.
-/

namespace KnotContact.Gluing.Motion

/-- The parts of a motion are bounded. -/
theorem IsMotion.exists_norm_part_le {U : Type*} [Fintype U] {m : Motion U} {X : Finset ℝ}
    (hm : m.IsMotion X) : ∃ C ≥ 0, ∀ z, ‖m.part z‖ ≤ C := by
  obtain ⟨K, hK, -, h0⟩ := hm.support
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hm.continuous_part.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hC z hz).trans (le_max_left _ _)
  · rw [h0 z hz, norm_zero]
    exact le_max_right _ _

end KnotContact.Gluing.Motion
