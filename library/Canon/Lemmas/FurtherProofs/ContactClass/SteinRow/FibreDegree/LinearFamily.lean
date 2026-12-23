/-
The derivative of the solution of a family of linear equations at a zero of the right side.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solutions of linear equations at a zero of the right side

A continuous family of injective linear maps need not be differentiable for the solution of the
equations it gives to be so at a point where the right side vanishes.

## Main results

* `FurtherProofs.ContactClass.exists_hasFDerivAt_of_injective_family`: the derivative of the
  solution.
-/

open scoped Topology
open Asymptotics Filter Function

namespace FurtherProofs.ContactClass

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous family of linear maps applied to a function is differentiable at a zero of the
function. -/
theorem hasFDerivAt_clm_apply_of_eq_zero {C : X → E →L[ℝ] F} {x₀ : X} (hC : ContinuousAt C x₀)
    {f : X → E} {f' : X →L[ℝ] E} (hf : HasFDerivAt f f' x₀) (h0 : f x₀ = 0) :
    HasFDerivAt (fun x => C x (f x)) ((C x₀).comp f') x₀ := by
  have h1 : (fun x => C x - C x₀) =o[𝓝 x₀] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hC)
  have h2 : f =O[𝓝 x₀] fun x => x - x₀ := by simpa [h0] using hf.isBigO_sub
  have h3 : (fun x => (C x - C x₀) (f x)) =o[𝓝 x₀] fun x => x - x₀ := by
    have h := h1.norm_left.mul_isBigO h2.norm_norm
    simp only [one_mul] at h
    exact ((IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      simpa using (C x - C x₀).le_opNorm (f x))).trans_isLittleO h).of_norm_right
  have h4 := ((C x₀).hasFDerivAt.comp x₀ hf).isLittleO.add h3
  refine .of_isLittleO (h4.congr_left fun x => ?_)
  simp [h0]

/-- **The solution of a continuous family of injective linear equations** has a derivative at a
zero of the right side. -/
theorem exists_hasFDerivAt_of_injective_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {T : X → E →L[ℝ] F} {x₀ : X} (hT : ContinuousAt T x₀) (hi : Injective (T x₀)) {w : X → E}
    {N : X → F} {N' : X →L[ℝ] F} (hN : HasFDerivAt N N' x₀) (h0 : N x₀ = 0)
    (hw : ∀ᶠ x in 𝓝 x₀, T x (w x) = N x) :
    ∃ A : X →L[ℝ] E, HasFDerivAt w A x₀ ∧ (T x₀).comp A = N' := by
  obtain ⟨P₀, hP₀⟩ := (T x₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  set P : F →L[ℝ] E := LinearMap.toContinuousLinearMap P₀
  have hB0 : P.comp (T x₀) = 1 := ContinuousLinearMap.ext fun v => DFunLike.congr_fun hP₀ v
  have hBc : ContinuousAt (fun x => P.comp (T x)) x₀ := continuousAt_const.clm_comp hT
  have hU : ∀ᶠ x in 𝓝 x₀, IsUnit (P.comp (T x)) :=
    hBc.eventually_mem (Units.isOpen.mem_nhds (by rw [hB0]; exact isUnit_one))
  have hinv : ContinuousAt (fun x => Ring.inverse (P.comp (T x))) x₀ := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hBc
    rw [hB0]
    exact NormedRing.inverse_continuousAt 1
  have hwd := (hasFDerivAt_clm_apply_of_eq_zero hinv (P.hasFDerivAt.comp x₀ hN)
    (by simp [h0])).congr_of_eventuallyEq (f₁ := w) (by
      filter_upwards [hU, hw] with x hx hwx
      have e := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hx) (w x)
      rw [comp_apply, ← hwx]
      exact e.symm)
  have hw0 : w x₀ = 0 := hi (by rw [hw.self_of_nhds, h0, map_zero])
  exact ⟨_, hwd, (hasFDerivAt_clm_apply_of_eq_zero hT hwd hw0).unique
    (hN.congr_of_eventuallyEq hw)⟩

end FurtherProofs.ContactClass
