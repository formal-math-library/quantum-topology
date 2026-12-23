/-
Parametrised balls which agree on the closed unit ball.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Parametrised balls which agree on the closed unit ball

Maps which are differentiable at a point of the closed unit ball and agree on it have the same
differential there, points of the sphere included.  So a ball is determined, as far as fillings
are concerned, by its values on the closed unit ball.

## Main results

* `Lasagna.tangentMap_eq_of_eqOn_closedBall`: equal tangent maps.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]

/-- Maps which agree on the closed unit ball have the same tangent maps over it. -/
theorem tangentMap_eq_of_eqOn_closedBall {f g : EuclideanSpace ℝ (Fin 4) → W}
    (h : EqOn f g (closedBall 0 1)) {v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hv : v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : MDifferentiableAt (𝓡 4) I f v.proj) (hg : MDifferentiableAt (𝓡 4) I g v.proj) :
    tangentMap (𝓡 4) I f v = tangentMap (𝓡 4) I g v := by
  have hu : UniqueMDiffWithinAt (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) v.proj :=
    (uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩).uniqueMDiffOn _ hv
  rw [← tangentMapWithin_eq_tangentMap hu hf, ← tangentMapWithin_eq_tangentMap hu hg]
  exact tangentMapWithin_congr h v hv

end Lasagna
