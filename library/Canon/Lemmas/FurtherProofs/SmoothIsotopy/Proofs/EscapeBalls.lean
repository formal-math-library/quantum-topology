/-
Spheres bound balls in a part of space if each point outside it can escape to infinity.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop

/-!
# Balls in a part of space from whose complement one can escape

A smooth sphere in Euclidean three-space bounds a ball by Alexander's theorem.  If each point
outside a set lies in an unbounded preconnected set outside it, then a ball whose boundary lies in
the set lies in the set.

## Main results

* `FurtherProofs.SmoothIsotopy.spheresBoundBalls_of_escape`
-/

open Set Metric
open scoped Manifold

namespace FurtherProofs.SmoothIsotopy

open Canon.Chartwise

/-- Smooth spheres bound balls in a part of space if each point outside lies in an unbounded
preconnected set outside. -/
theorem spheresBoundBalls_of_escape {O : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ y ∉ O, ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected C ∧ y ∈ C ∧ Disjoint C O ∧
      ¬ Bornology.IsBounded C) : SpheresBoundBalls O := by
  refine SpheresBoundBalls.of_not_subset_ball (P := univ)
    (CassonGordon.BallsIn.spheresBoundBalls (CassonGordon.ballsIn_of_chart
      (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))) contMDiffOn_id contMDiffOn_id
      rfl)) (subset_univ O) fun y _ hy => ?_
  obtain ⟨C, hC, hyC, hCO, hb⟩ := h y hy
  refine ⟨C, hC, hyC, hCO, fun Φ hΦ _ hsub => hb ?_⟩
  exact (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image_of_continuousOn
    (Φ.continuousOn_symm.mono (hΦ ▸ subset_univ _))).isBounded).subset
    (hsub.trans (image_mono ball_subset_closedBall))

end FurtherProofs.SmoothIsotopy
