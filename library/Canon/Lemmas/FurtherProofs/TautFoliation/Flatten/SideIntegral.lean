/-
Integrals of a function of space in the direction of the second coordinate.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Integrals to the side

For a smooth function `ρ` on space the integral of `ρ` in the direction of the second coordinate,
from the plane on which this coordinate vanishes, is smooth.

## Main definitions

* `FurtherProofs.TautFoliation.sideIntegral ρ`: the integral.
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The integral of `ρ` in the direction of the second coordinate, from zero. -/
def sideIntegral (ρ : Space → ℝ) (y : Space) : ℝ := ∫ r in (0 : ℝ)..y 1, ρ !₂[y 0, r, y 2]

variable {ρ : Space → ℝ}

/-- The integral is smooth. -/
theorem contDiff_sideIntegral (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (sideIntegral ρ) := by
  have h1 : sideIntegral ρ = fun y => y 1 * ∫ s in (0 : ℝ)..1, ρ !₂[y 0, y 1 * s, y 2] := by
    funext y
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun r => ρ !₂[y 0, r, y 2]) (y 1)
    rw [mul_zero, mul_one] at h
    exact h.symm
  rw [h1]
  refine ContDiff.mul (by fun_prop) (contDiff_intervalIntegral_of_contDiff (hρ.comp ?_))
  rw [contDiff_euclidean]
  intro l
  fin_cases l <;> simp <;> fun_prop

/-- The derivative in the direction of the second coordinate is the function. -/
theorem fderiv_sideIntegral_one (hρ : ContDiff ℝ ∞ ρ) (y : Space) :
    fderiv ℝ (sideIntegral ρ) y (EuclideanSpace.single 1 1) = ρ y := by
  have hc : Continuous fun r : ℝ => ρ !₂[y 0, r, y 2] := hρ.continuous.comp (by fun_prop)
  have h1 : (!₂[y 0, y 1, y 2] : Space) = y := by
    ext l
    fin_cases l <;> rfl
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (y 1))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [h1] at h2
  refine (((contDiff_sideIntegral hρ).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt _)
    |>.unique ?_
  have h3 := HasDerivAt.comp (0 : ℝ) (h₂ := fun u => ∫ r in (0 : ℝ)..u, ρ !₂[y 0, r, y 2])
    (h := fun s : ℝ => y 1 + s) (by simpa using h2) ((hasDerivAt_id (0 : ℝ)).const_add (y 1))
  refine (h3.congr_deriv (mul_one _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp [sideIntegral]

/-- If the function does not depend on the third coordinate between a point and the plane, neither
does the integral. -/
theorem fderiv_sideIntegral_two (hρ : ContDiff ℝ ∞ ρ) {y : Space} (h : ∀ r ∈ uIcc 0 (y 1),
    fderiv ℝ ρ !₂[y 0, r, y 2] (EuclideanSpace.single 2 1) = 0) :
    fderiv ℝ (sideIntegral ρ) y (EuclideanSpace.single 2 1) = 0 := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => ρ !₂[y 0, p.2, y 2 + p.1] := by
    refine (hρ.of_le (by simp)).comp ?_
    rw [contDiff_euclidean]
    intro l
    fin_cases l <;> simp <;> fun_prop
  have h2 := ParametricInterval.hasFDerivAt_integral (a := 0) (b := y 1) isOpen_univ
    h1.contDiffOn (mem_univ (0 : ℝ))
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_,
    intervalIntegral.integral_zero] at h2
  · have h3 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..y 1, ρ !₂[y 0, r, y 2 + s]) 0 0 := by
      simpa using h2.hasDerivAt
    refine (((contDiff_sideIntegral hρ).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt _)
      |>.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp [sideIntegral]
  · have h4 := ((hρ.differentiable (by simp) !₂[y 0, r, y 2]).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.single 2 1))
    rw [h r hr] at h4
    refine ContinuousLinearMap.ext_ring (((h1.differentiable one_ne_zero
      (0, r)).hasFDerivAt.hasLineDerivAt (1, 0)).unique (HasDerivAt.congr_of_eventuallyEq h4
        (.of_forall fun s => congrArg ρ ?_)))
    ext l
    fin_cases l <;> simp

/-- The integral of a non-negative function has the sign of the second coordinate. -/
theorem mul_sideIntegral_nonneg {y : Space} (h : ∀ r ∈ uIcc 0 (y 1), 0 ≤ ρ !₂[y 0, r, y 2]) :
    0 ≤ y 1 * sideIntegral ρ y := by
  rcases le_total 0 (y 1) with h1 | h1
  · exact mul_nonneg h1 (intervalIntegral.integral_nonneg h1 fun r hr => h r (uIcc_of_le h1 ▸ hr))
  · refine mul_nonneg_of_nonpos_of_nonpos h1 ?_
    rw [sideIntegral, intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg h1 fun r hr => h r (uIcc_of_ge h1 ▸ hr)

/-- The integral of a bounded function. -/
theorem abs_sideIntegral_le {y : Space} {C : ℝ}
    (h : ∀ r ∈ uIcc 0 (y 1), |ρ !₂[y 0, r, y 2]| ≤ C) : |sideIntegral ρ y| ≤ C * |y 1| := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => ρ !₂[y 0, r, y 2])
    fun r hr => h r (uIoc_subset_uIcc hr)
  rwa [sub_zero] at h1

end FurtherProofs.TautFoliation

end
