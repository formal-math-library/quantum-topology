/-
The neck of a handle, and the lines of a fan in it.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The neck of a handle

When a handle is attached to a handlebody the two sides of its middle disc are reached by the lines
of a fan which run through the two ends of the handle. In suitable coordinates the handle is the
neck `q₀² + q₁² ≤ 1 + q₂²`, the disc lies in the plane `q₂ = 0`, and before the handle is attached
its two ends are separated by a smooth function.

## Main definitions

* `neck`, `neckCut`: the equations of the surface after and before the handle is attached.
* `neckLine ε`: the direction of the lines in the half `0 < ε * q₂` of the neck.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The neck of a handle is the set where this function is not positive. -/
def neck (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 0 ^ 2 + q 1 ^ 2 - 1 - q 2 ^ 2

/-- The two ends of the neck, before they are joined, are the set where this function is not
positive. -/
def neckCut (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  neck q + 3 / 2 * Real.smoothTransition (2 - 8 * q 2 ^ 2)

/-- The direction of the lines which run through the half `0 < ε * q₂` of the neck, from its middle
disc and its wall to its end. On the wall it is normal to the wall. -/
def neckLine (ε : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 * ε * q 2 - 4) * q 0, (2 * ε * q 2 - 4) * q 1,
    ε * (1 - q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2) + 4 * q 2]

theorem contDiff_neck : ContDiff ℝ ∞ neck := by
  unfold neck
  fun_prop

theorem contDiff_neckCut : ContDiff ℝ ∞ neckCut := by
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have := contDiff_neck
  unfold neckCut
  fun_prop

theorem contDiff_neckLine (ε : ℝ) : ContDiff ℝ ∞ (neckLine ε) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [neckLine] <;> fun_prop

/-- The ends of the neck lie in the neck. -/
theorem neck_le_neckCut (q : EuclideanSpace ℝ (Fin 3)) : neck q ≤ neckCut q :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))

/-- The two ends are apart. -/
theorem neckCut_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) : 0 < neckCut q := by
  rw [neckCut, neck, hq, Real.smoothTransition.one_of_one_le (by norm_num)]
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- Far from the middle disc the surface does not change. -/
theorem neckCut_eq_neck {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 / 2 ≤ |q 2|) :
    neckCut q = neck q := by
  have h : 1 / 4 ≤ q 2 ^ 2 := by nlinarith [abs_nonneg (q 2), sq_abs (q 2)]
  rw [neckCut, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

end FurtherProofs.KuperbergFramed

end
