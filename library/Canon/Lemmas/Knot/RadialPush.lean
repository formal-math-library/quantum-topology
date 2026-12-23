/-
Radial pushes of subsets of Euclidean 3-space into the 4-ball.
-/
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial pushes

The radial push `x ↦ r x • stereoInv x` with positive radius `r` is undone by radial projection
followed by stereographic projection, a map that is smooth at the pushed points.

## Main results

* `Knot.stereoProj_normalize_smul_stereoInv`: the left inverse.
* `Knot.contDiffAt_stereoProj_normalize`: its smoothness.
-/

open scoped ContDiff

namespace Knot

/-- Radial projection followed by stereographic projection undoes a radial push. -/
theorem stereoProj_normalize_smul_stereoInv {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    stereoProj (‖r • (stereoInv x : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      r • (stereoInv x : EuclideanSpace ℝ (Fin 4))) = x := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul, stereoProj_stereoInv]

/-- Radial projection followed by stereographic projection is smooth off the ray of the pole. -/
theorem contDiffAt_stereoProj_normalize {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => stereoProj (‖y‖⁻¹ • y))
      (r • (stereoInv x : EuclideanSpace ℝ (Fin 4))) := by
  set z := r • (stereoInv x : EuclideanSpace ℝ (Fin 4))
  have hn : ‖z‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact hr.not_ge hn.ge
  have hu : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) z :=
    ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul contDiffAt_id
  have hval : ‖z‖⁻¹ • z = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) => w j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hp : ContDiffAt ℝ ∞ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    refine ((contDiffAt_const.sub (hc 3).contDiffAt).inv
      (sub_ne_zero.2 (stereoInv_apply_three_ne_one x).symm)).smul ?_
    refine (contDiff_euclidean.2 fun i => ?_).contDiffAt
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact ContDiffAt.comp (g := stereoProj) _ (by rw [hval]; exact hp) hu

end Knot
