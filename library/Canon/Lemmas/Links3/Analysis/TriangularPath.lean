/-
A path of projections that are triangular matrices.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# A path of triangular projections

Let `p`, `a`, `b` be elements of an algebra with `p² = p`, `a p = a`, `p b = b` and
`p a = b p = b a = 0`.  Then `p + t a + t² b + t³ a b` is a path of projections, and its adiabatic
transport is `1 + t a - t² b - (2/3) t³ a b`.  This file has the derivatives of the two curves.

## Main results

* `Published3.TriangularPath.derivWithin_projection`,
  `Published3.TriangularPath.eq_of_hasDerivWithinAt`: the derivatives at the time `1`.
-/

open Set

namespace Published3.TriangularPath

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivative of the path. -/
theorem hasDerivAt_projection (p a b : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => p + t • a + t ^ 2 • b + t ^ 3 • (a * b))
      (a + (2 * t) • b + (3 * t ^ 2) • (a * b)) t := by
  have h := (((hasDerivAt_id t).smul_const a).const_add p).fun_add
    ((hasDerivAt_pow 2 t).smul_const b) |>.fun_add ((hasDerivAt_pow 3 t).smul_const (a * b))
  exact h.congr_deriv (by simp)

/-- The derivative of the transport. -/
theorem hasDerivAt_transport (a b : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + t • a - t ^ 2 • b - (2 / 3 * t ^ 3) • (a * b))
      (a - (2 * t) • b - (2 * t ^ 2) • (a * b)) t := by
  have h := (((hasDerivAt_id t).smul_const a).const_add 1).fun_sub
    ((hasDerivAt_pow 2 t).smul_const b) |>.fun_sub
      (((hasDerivAt_pow 3 t).const_mul (2 / 3)).smul_const (a * b))
  refine h.congr_deriv ?_
  match_scalars <;> ring1

/-- Derivatives at the time `1` in the interval from `0` to `1` are unique. -/
theorem uniqueDiffWithinAt : UniqueDiffWithinAt ℝ (uIcc (0 : ℝ) 1) 1 :=
  uniqueDiffOn_Icc (by simp) 1 right_mem_uIcc

/-- The derivative of the path at the time `1`, computed in the interval from `0` to `1`. -/
theorem derivWithin_projection (p a b : A) :
    derivWithin (fun t : ℝ => p + t • a + t ^ 2 • b + t ^ 3 • (a * b)) (uIcc 0 1) 1 =
      a + (2 : ℝ) • b + (3 : ℝ) • (a * b) := by
  simpa using (hasDerivAt_projection p a b 1).hasDerivWithinAt.derivWithin uniqueDiffWithinAt

/-- The derivative of the transport at the time `1`, computed in the interval from `0` to `1`. -/
theorem eq_of_hasDerivWithinAt {a b D : A} (h : HasDerivWithinAt
    (fun t : ℝ => 1 + t • a - t ^ 2 • b - (2 / 3 * t ^ 3) • (a * b)) D (uIcc 0 1) 1) :
    D = a - (2 : ℝ) • b - (2 : ℝ) • (a * b) := by
  simpa using uniqueDiffWithinAt.eq_deriv _ h (hasDerivAt_transport a b 1).hasDerivWithinAt

end Published3.TriangularPath
