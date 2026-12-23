/-
Closed components that two Kirby tangles have in common.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Tangle.ClosedCurves

/-!
# Common closed components of Kirby tangles

A closed component of a Kirby tangle is one of every Kirby tangle that consists of it and of a
closed set disjoint from it.

## Main results

* `Kirby.CubeTangle.mem_closedComponents_of_isClosed`
-/

open Set

namespace Kirby.CubeTangle

variable {X Y X' Y' : Finset ℝ}

/-- **A closed component** of `K` is one of `K'` if the rest of `K'` is closed. -/
theorem mem_closedComponents_of_isClosed {K : CubeTangle X Y} {K' : CubeTangle X' Y'}
    {C : Set (ℝ × ℝ × ℝ)} (hC : C ∈ K.closedComponents) (hCK : C ⊆ K'.undotted)
    (hc : IsClosed (K'.undotted \ C)) : C ∈ K'.closedComponents := by
  obtain ⟨h1, h2, h3, -⟩ := K.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.1 hC
  refine K'.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.2
    ⟨?_, h2, h3, _, hc.isOpen_compl, ?_⟩
  · rw [K.width_eq, K.height_eq] at h1
    rwa [K'.width_eq, K'.height_eq]
  · change K'.undotted ∩ (K'.undotted \ C)ᶜ = C
    rw [← Set.sdiff_eq, sdiff_sdiff_cancel_left hCK]

end Kirby.CubeTangle
