/-
The interior and the boundary circles of a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface

/-!
# The interior and the boundary of a planar surface

In the plane, the interior of a planar surface with `n` holes is its open part, and its frontier
consists of the outer circle and the boundary circles of the holes.

## Main results

* `GoldmanTuraev.PlanarSurface.interior_carrier`
* `GoldmanTuraev.PlanarSurface.frontier_carrier`
-/

open Metric

namespace GoldmanTuraev.PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The open part of a planar surface is its interior in the plane. -/
theorem interior_carrier : interior P.carrier = P.openPart := by
  rw [carrier, Set.sdiff_eq, interior_inter, interior_compl,
    interior_closedBall _ P.radius_pos.ne', closure_iUnion_of_finite]
  simp only [closure_ball _ (P.holeRadius_pos _).ne']
  rfl

/-- The frontier of a planar surface consists of `n + 1` circles: the outer one and those of the
holes. -/
theorem frontier_carrier : frontier P.carrier =
    sphere P.centre P.radius ∪ ⋃ i, sphere (P.holeCentre i) (P.holeRadius i) := by
  have hcl : IsClosed P.carrier := isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  rw [hcl.frontier_eq, interior_carrier]
  ext x
  simp only [carrier, openPart, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, mem_closedBall,
    mem_ball, mem_sphere, TopologicalSpace.Opens.coe_mk, not_exists, not_lt, not_and, not_forall,
    not_not]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ?_, ?_⟩
  · rcases h1.lt_or_eq with h | h
    · obtain ⟨i, hi⟩ := h3 h
      exact Or.inr ⟨i, le_antisymm hi (h2 i)⟩
    · exact Or.inl h
  · rintro (h | ⟨i, hi⟩)
    · refine ⟨⟨h.le, fun i => not_lt.1 fun hlt => ?_⟩, fun h' => absurd h h'.ne⟩
      exact (mem_ball.1 (P.subset_ball i (mem_closedBall.2 hlt.le))).ne h
    · refine ⟨⟨(mem_ball.1 (P.subset_ball i (mem_closedBall.2 hi.le))).le, fun j => ?_⟩,
        fun _ => ⟨i, hi.le⟩⟩
      rcases eq_or_ne i j with rfl | hij
      · exact hi.ge
      · exact not_lt.1 fun hlt => Set.disjoint_left.1 (P.disjoint hij) (mem_closedBall.2 hi.le)
          (mem_closedBall.2 hlt.le)

end GoldmanTuraev.PlanarSurface
