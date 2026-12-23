/-
The points of the sphere as complex lines.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The sphere of lines

The points of the unit sphere in `ℝ³` are the complex lines in `ℂ²`, and opposite points are
orthogonal lines.

## Main definition

* `FurtherProofs.InstantonKnot.sphereLine x`: the projection onto the line `x`.

## Main result

* `FurtherProofs.InstantonKnot.sphereLine_mul_ne_zero`: only opposite points are orthogonal.
-/

open Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The projection onto the complex line in `ℂ²` which is a point of the unit sphere. -/
def sphereLine (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + x.1 0) / 2, (x.1 1 - x.1 2 * Complex.I) / 2;
    (x.1 1 + x.1 2 * Complex.I) / 2, (1 - x.1 0) / 2]

/-- **Lines are not orthogonal** if the points are not opposite. -/
theorem sphereLine_mul_ne_zero {x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : x ≠ -y) :
    sphereLine x * sphereLine y ≠ 0 := by
  have hn (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere z
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_three] using h
  intro h0
  have h1 : x.1 0 * y.1 0 + x.1 1 * y.1 1 + x.1 2 * y.1 2 = -1 := by
    have h2 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.trace.re) h0
    simp [sphereLine, Matrix.trace_fin_two] at h2
    linarith
  have h2 : (x.1 0 + y.1 0) ^ 2 + (x.1 1 + y.1 1) ^ 2 + (x.1 2 + y.1 2) ^ 2 = 0 := by
    linear_combination hn x + hn y + 2 * h1
  refine h (Subtype.ext (PiLp.ext fun i => ?_))
  have h3 : x.1 i + y.1 i = 0 := by
    fin_cases i <;> refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (x.1 0 + y.1 0), sq_nonneg (x.1 1 + y.1 1), sq_nonneg (x.1 2 + y.1 2)]
  simpa using eq_neg_of_add_eq_zero_left h3

end FurtherProofs.InstantonKnot
