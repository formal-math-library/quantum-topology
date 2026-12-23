/-
The nodal cubic in the complex plane of dimension two.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The nodal cubic

The curve `v ↦ (v² - 1, v³ - v)` in `ℂ²` is a holomorphic immersion with closed image that takes the
value zero twice.

## Main results

* `FurtherNotions.KahlerFloer.isImmersion_nodalCubic`: it is an immersion.
* `FurtherNotions.KahlerFloer.isClosed_range_nodalCubic`: its image is closed.
* `FurtherNotions.KahlerFloer.not_injective_nodalCubic`: it is not injective.
-/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer

/-- The nodal cubic `v ↦ (v² - 1, v³ - v)` in Hermitian `ℂ²`. -/
def nodalCubic (v : Fin 1 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![v 0 ^ 2 - 1, v 0 ^ 3 - v 0]

theorem contDiff_nodalCubic : ContDiff ℂ ∞ nodalCubic := by
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The differential of the curve is complex linear. -/
theorem mfderiv_nodalCubic (p : Fin 1 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) nodalCubic p =
      (fderiv ℂ nodalCubic p).restrictScalars ℝ :=
  mfderiv_eq_fderiv.trans
    ((contDiff_nodalCubic.differentiable (by simp) p).hasFDerivAt.restrictScalars ℝ).fderiv

theorem fderiv_nodalCubic_apply (p v : Fin 1 → ℂ) :
    fderiv ℂ nodalCubic p v 0 = 2 * p 0 * v 0 ∧
      fderiv ℂ nodalCubic p v 1 = (3 * p 0 ^ 2 - 1) * v 0 := by
  have h := (contDiff_nodalCubic.differentiable (by simp) p).hasFDerivAt
  have hc (i : Fin 2) : HasFDerivAt (fun v => nodalCubic v i)
      ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).comp (fderiv ℂ nodalCubic p)) p :=
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).hasFDerivAt.comp p h
  have e : HasFDerivAt (fun v : Fin 1 → ℂ => v 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) p := hasFDerivAt_apply 0 p
  have h0 := DFunLike.congr_fun ((hc 0).unique ((e.pow 2).sub_const 1)) v
  have h1 := DFunLike.congr_fun ((hc 1).unique ((e.pow 3).sub e)) v
  refine ⟨by simpa using h0, ?_⟩
  simp at h1
  rw [h1]
  ring

/-- It is an immersion. -/
theorem isImmersion_nodalCubic :
    IsImmersion 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞ nodalCubic := by
  refine Manifold.isImmersion_of_injective_mfderiv (by simp)
    (contDiff_nodalCubic.restrict_scalars ℝ).contMDiff fun p (a b : Fin 1 → ℂ) hab => ?_
  rw [mfderiv_nodalCubic] at hab
  have hab' : fderiv ℂ nodalCubic p a = fderiv ℂ nodalCubic p b := hab
  have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) hab'
  have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 1) hab'
  simp only [fderiv_nodalCubic_apply] at h0 h1
  refine funext fun k => ?_
  rw [Subsingleton.elim k 0]
  linear_combination (3 / 2 * p 0) * h0 - h1

/-- Its image is closed. -/
theorem isClosed_range_nodalCubic : IsClosed (range nodalCubic) := by
  have h : range nodalCubic = {w : EuclideanSpace ℂ (Fin 2) | w 1 ^ 2 = w 0 ^ 2 * (w 0 + 1)} := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, rfl⟩
      simp [nodalCubic]
      ring
    · have hw' : w 1 ^ 2 = w 0 ^ 2 * (w 0 + 1) := hw
      rcases eq_or_ne (w 0) 0 with h0 | h0
      · refine ⟨fun _ => 1, ?_⟩
        ext i
        fin_cases i
        · simp [nodalCubic, h0]
        · have h1 : w 1 = 0 := by simpa [h0] using hw'
          simp [nodalCubic, h1]
      · refine ⟨fun _ => w 1 / w 0, ?_⟩
        have h2 : (w 1 / w 0) ^ 2 = w 0 + 1 := by
          rw [div_pow, hw', mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
        ext i
        fin_cases i
        · simp [nodalCubic, h2]
        · simp only [nodalCubic]
          simp
          rw [pow_succ, h2, add_mul, mul_div_cancel₀ _ h0]
          ring
  rw [h]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- It passes twice through the origin. -/
theorem not_injective_nodalCubic : ¬ Function.Injective nodalCubic := fun h => by
  have h1 : nodalCubic (fun _ => 1) = nodalCubic (fun _ => -1) := by
    norm_num [nodalCubic]
  have := congrFun (h h1) 0
  norm_num at this

end FurtherNotions.KahlerFloer

end
