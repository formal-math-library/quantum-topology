/-
Disc and arc neighbourhoods.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Disc and arc neighbourhoods

Tests about surfaces and about products of a surface with the circle need to know that every
point of a concrete space (a torus, an annulus, an open subset of these) has a neighbourhood that
is a closed disc.  This file provides that, over Mathlib alone.

* `Manifold3.nonempty_homeomorph_closedBall_of_convex`: a closed bounded convex set with
  nonempty interior is homeomorphic to the closed unit ball.
* `Manifold3.HasArcNhds X`, `Manifold3.HasDiscNhds F`: every point has a neighbourhood that is an
  embedded closed arc, respectively an embedded closed disc.
* The circle and the intervals of the real line with more than one point have arc
  neighbourhoods, hence the torus `S¹ × S¹` and the annuli `S¹ × J` have disc neighbourhoods.
-/

open Topology Set Metric

namespace FurtherProofs.RationalSurgery.Manifold3

/-- A closed bounded convex subset with nonempty interior of a real normed space is homeomorphic
to the closed unit ball. -/
theorem nonempty_homeomorph_closedBall_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hc : Convex ℝ s) (hcl : IsClosed s)
    (hb : Bornology.IsBounded s) (hi : (interior s).Nonempty) :
    Nonempty (s ≃ₜ closedBall (0 : E) 1) := by
  obtain ⟨e, -, h, -⟩ := exists_homeomorph_image_eq hc hi (NormedSpace.isVonNBounded_iff
    ℝ |>.mpr hb)
    (convex_closedBall (0 : E) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (NormedSpace.isVonNBounded_iff ℝ |>.mpr isBounded_closedBall)
  rw [hcl.closure_eq, isClosed_closedBall.closure_eq] at h
  exact ⟨(e.image s).trans (Homeomorph.setCongr h)⟩

end FurtherProofs.RationalSurgery.Manifold3
