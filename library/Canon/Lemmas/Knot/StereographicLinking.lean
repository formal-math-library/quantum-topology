/-
The great circle of the 3-sphere and the parallel of its twisted tube, as the image of a link of
Euclidean space with a known Gauss linking integral.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.StereographicParallel

/-!
# The great circle and the parallel of its twisted tube

* `Knot.SphereTube.exists_toSphere_eq_corePair_tube`: the great circle and the parallel of its
  `k` times twisted tube form the image in the 3-sphere of a link of `ℝ³` whose two components have
  Gauss linking integral `4πk`.

Nothing here depends on the definition of the linking number.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric

noncomputable section

namespace Knot

namespace SphereTube

/-- The great circle of the 3-sphere and the parallel of its `k` times twisted tube form the image
of a link of `ℝ³` whose two components have Gauss linking integral `4πk`. -/
theorem exists_toSphere_eq_corePair_tube (k : ℤ) :
    ∃ k₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      k₀.toSphere = (tube k).corePair 0 ∧ linkingIntegral (k₀ 0) (k₀ 1) = 4 * Real.pi * k := by
  refine Link.exists_toSphere_eq_of_greatCircle_parallel k _ (fun t => ?_) (fun t => ?_)
  · rw [Tube.corePair_zero]
    exact coe_greatCircle 0 t
  · rw [Tube.corePair_one]
    exact tubeFun_one k t

end SphereTube

end Knot
