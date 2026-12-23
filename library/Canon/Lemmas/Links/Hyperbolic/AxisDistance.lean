import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Published.Hyperbolic.AxisDistance

/-!
# The distance to the vertical axis in coordinates

## Main results

* `Published.Hyperbolic.cosh_axisDist`: the hyperbolic cosine of the distance from a point `x` of
  the upper half-space to the geodesic from `0` to `∞` is `|x| / xₙ`.
* `Published.Hyperbolic.axisDist_eq_dist`: the point of the geodesic nearest to `x` is the point at
  height `|x|`.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)
open Hyperbolic.HalfSpaceModel

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The point at height `t` of the geodesic from `0` to `∞`. -/
def axisPoint (n : ℕ) (t : ℝ) (ht : 0 < t) : HalfSpaceModel n :=
  ⟨EuclideanSpace.single (Fin.last n) t, by simpa using ht⟩

/-- The point at height `t` above the origin lies on the geodesic from `0` to `∞`. -/
theorem axisPoint_mem_verticalAxis (t : ℝ) (ht : 0 < t) : axisPoint n t ht ∈ verticalAxis n :=
  fun i => by
    change EuclideanSpace.single (Fin.last n) t i.castSucc = 0
    simp [(Fin.castSucc_lt_last i).ne]

/-- Every point of the geodesic from `0` to `∞` is the point above the origin at its height. -/
theorem eq_axisPoint {x : HalfSpaceModel n} (hx : x ∈ verticalAxis n) :
    x = axisPoint n x.height x.2 := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change x.1 i = EuclideanSpace.single (Fin.last n) x.height i
  induction i using Fin.lastCases with
  | last => simp [height]
  | cast i => simpa [(Fin.castSucc_lt_last i).ne] using hx i

/-- The hyperbolic cosine of the distance from `x` to the point at height `t` above the origin is
`(|x|² + t²) / (2 t xₙ)`. -/
theorem cosh_dist_axisPoint (x : HalfSpaceModel n) (t : ℝ) (ht : 0 < t) :
    Real.cosh (dist x (axisPoint n t ht)) = (‖x.1‖ ^ 2 + t ^ 2) / (2 * t * x.height) := by
  have hx : 0 < x.height := x.2
  have h1 : (axisPoint n t ht).height = t := by simp [height, axisPoint]
  have h2 : ‖x.1 - (axisPoint n t ht).1‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * (t * x.height) + t ^ 2 := by
    rw [norm_sub_sq_real, axisPoint, EuclideanSpace.inner_single_right, PiLp.norm_single,
      Real.norm_eq_abs, sq_abs]
    rfl
  rw [cosh_dist, h1, h2]
  field_simp
  ring

/-- A point of the upper half-space is not the origin. -/
theorem norm_pos (x : HalfSpaceModel n) : 0 < ‖x.1‖ := by
  refine norm_pos_iff.2 fun h => x.2.ne' ?_
  rw [h]
  rfl

/-- The distance from `x` to the geodesic from `0` to `∞` is the distance to the point of the
geodesic at height `|x|`. -/
theorem axisDist_eq_dist (x : HalfSpaceModel n) :
    axisDist x = dist x (axisPoint n ‖x.1‖ (norm_pos x)) := by
  have hx : 0 < x.height := x.2
  have hn := norm_pos x
  refine le_antisymm (Metric.infDist_le_dist_of_mem (axisPoint_mem_verticalAxis _ _)) ?_
  refine (Metric.le_infDist ⟨_, axisPoint_mem_verticalAxis _ hn⟩).2 fun {y} hy => ?_
  have ht : 0 < y.height := y.2
  have h : dist x y = dist x (axisPoint n y.height ht) := congrArg (dist x) (eq_axisPoint hy)
  refine (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).1 ?_
  rw [h, cosh_dist_axisPoint, cosh_dist_axisPoint,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hn.le hx.le) (sq_nonneg (‖x.1‖ - y.height))]

/-- The distance from the geodesic from `0` to `∞` is not negative. -/
theorem axisDist_nonneg (x : HalfSpaceModel n) : 0 ≤ axisDist x :=
  Metric.infDist_nonneg

/-- The hyperbolic cosine of the distance from a point `x` of the upper half-space to the geodesic
from `0` to `∞` is the Euclidean norm of `x` divided by the height of `x`. -/
theorem cosh_axisDist (x : HalfSpaceModel n) : Real.cosh (axisDist x) = ‖x.1‖ / x.height := by
  have hx : 0 < x.height := x.2
  have hn := norm_pos x
  rw [axisDist_eq_dist, cosh_dist_axisPoint]
  field_simp
  ring

end Published.Hyperbolic

end
