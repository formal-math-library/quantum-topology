/-
Coordinates that compare two nearby points of the 3-sphere.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinates that compare two points of the 3-sphere

The quaternion frame `v i, v j, v k` at the point `v` of the unit sphere of `ℝ⁴` gives three
coordinates of a second point `u`: its scalar products with the frame.  They vanish exactly at
`u = ± v`, they change their sign when `u` and `v` are exchanged, and at `u = v` they turn the
velocities of a curve through `u` and of a surface through `v` into a frame with the sign of the
determinant of `ℝ⁴` of position, curve and surface.

## Main results

* `Knot.eq_of_frameCoord_eq_zero`: the coordinates separate nearby points.
* `Knot.frameCoord_swap`: exchanging the points reverses them.
* `Knot.det_frameCoord`: the determinant at a common point.
-/

open scoped RealInnerProductSpace
open Manifold

noncomputable section

namespace Knot

/-- The three scalar products of `u` with the quaternion frame at `v`. -/
def frameCoord (u v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  fun i => ⟪u, quatMul v (EuclideanSpace.single i 1)⟫

/-- The coordinates, written out. -/
theorem frameCoord_eq (u v : EuclideanSpace ℝ (Fin 4)) :
    frameCoord u v = ![-(u 0 * v 1) + u 1 * v 0 + u 2 * v 3 - u 3 * v 2,
      -(u 0 * v 2) - u 1 * v 3 + u 2 * v 0 + u 3 * v 1,
      -(u 0 * v 3) + u 1 * v 2 - u 2 * v 1 + u 3 * v 0] := by
  funext i
  fin_cases i <;>
    simp [frameCoord, PiLp.inner_apply, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
      quatMul_apply_two, quatMul_apply_three] <;> ring

/-- The coordinates depend continuously on the two points. -/
theorem continuous_frameCoord {X : Type*} [TopologicalSpace X] {f g : X → EuclideanSpace ℝ (Fin 4)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => frameCoord (f x) (g x) :=
  continuous_pi fun _ => hf.inner (continuous_quatMul.comp (hg.prodMk continuous_const))

/-- Exchanging the points reverses the coordinates. -/
theorem frameCoord_swap (u v : EuclideanSpace ℝ (Fin 4)) :
    frameCoord v u = -frameCoord u v := by
  rw [frameCoord_eq, frameCoord_eq]
  funext i
  fin_cases i <;> simp <;> ring

/-- A point has coordinates zero with respect to itself. -/
theorem frameCoord_self (u : EuclideanSpace ℝ (Fin 4)) : frameCoord u u = 0 :=
  funext fun _ => inner_quatMul_self _ _

/-- Unit vectors with positive scalar product and coordinates zero are equal. -/
theorem eq_of_frameCoord_eq_zero {u v : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : 0 < ⟪u, v⟫) (hz : frameCoord u v = 0) : u = v := by
  have h4 : ⟪u, v⟫ ^ 2 + ∑ i, frameCoord u v i ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [frameCoord_eq, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    ring
  simp [hz, hu, hv] at h4
  refine (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).1 ?_
  rcases h4 with h4 | h4
  · exact h4
  · linarith

/-- At a common point `u` the coordinates of the velocity `a` of a curve and, reversed, those of
the velocities `b`, `c` of a surface have the determinant of `u, a, b, c`, up to `‖u‖²`. -/
theorem det_frameCoord (u a b c : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of fun i j => ![frameCoord a u, frameCoord u b, frameCoord u c] j i).det =
      ‖u‖ ^ 2 * (Matrix.of ![u.ofLp, a.ofLp, b.ofLp, c.ofLp]).det := by
  simp only [frameCoord_eq, EuclideanSpace.norm_sq_eq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Knot
