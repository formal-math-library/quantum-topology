/-
The twisted tubes of the great circle of the 3-sphere in the coordinates of the standard tube.
-/
import Canon.Lemmas.Knot.SphereTube

/-!
# The twisted tubes of the great circle in the coordinates of the standard tube

The `k` times twisted tube of the great circle of the 3-sphere is the standard tube with its disc
coordinate rotated `k` times along the circle: `tube k (t, w) = tube 0 (t, e^{ikt} w)`.  In
particular the parallel `t ↦ tube k (t, 1)` of the twisted tube is the curve
`t ↦ tube 0 (t, e^{ikt})` on the boundary torus of the standard tube.
-/

open scoped Manifold

namespace Knot.SphereTube

/-- The `k` times twisted tube of the great circle is the standard tube with its disc coordinate
rotated `k` times along the circle. -/
theorem tube_apply_eq (k : ℤ) (t : ℝ) (w : ℂ) :
    tube k 0 (t, w) = tube 0 0 (t, Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) * w) := by
  apply Subtype.ext
  show tubeFun k (t, w) = tubeFun 0 (t, Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) * w)
  have h1 : twist k (t, w) =
      twist 0 (t, Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) * w) := by
    unfold twist
    simp
  have h2 : rho (t, w) = rho (t, Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) * w) := by
    unfold rho
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold tubeFun
  rw [h1, h2]

/-- The parallel of the `k` times twisted tube of the great circle is the curve
`t ↦ tube 0 (t, e^{ikt})` on the boundary torus of the standard tube. -/
theorem parallel_tube_apply (k : ℤ) (t : ℝ) :
    (tube k).parallel 0 0 t =
      tube 0 0 (t, 1 * Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  show tube k 0 (t, 1) = _
  rw [tube_apply_eq, mul_one, one_mul]

end Knot.SphereTube
