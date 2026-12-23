/-
The integrals of a one-form over segments.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive

/-!
# The integrals of a one-form over segments

## Main definitions

* `FurtherProofs.PropertyP.segmentIntegral β v x`: the integral over the segment from `x` to
  `x + v`.

## Main results

* `FurtherProofs.PropertyP.exists_hasFDerivAt_segmentIntegral`: its change when the segment moves.
-/

open scoped ContDiff Topology
open Set MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {β : F → F →L[ℝ] V} {W : Set F} {v x : F}

/-- The integral of the one-form `β` over the segment from `x` to `x + v`. -/
def segmentIntegral (β : F → F →L[ℝ] V) (v x : F) : V :=
  ∫ τ in (0 : ℝ)..1, β (x + τ • v) v

variable [FiniteDimensional ℝ F] [CompleteSpace V]

/-- **The change of the integral** when the segment moves is the integral of the exterior derivative
and the difference at the ends. -/
theorem exists_hasFDerivAt_segmentIntegral (hW : IsOpen W) (hβ : ContDiffOn ℝ ∞ β W)
    (hx : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • v ∈ W) :
    ∃ L : F →L[ℝ] V, HasFDerivAt (segmentIntegral β v) L x ∧ ∀ w, L w =
      (∫ τ in (0 : ℝ)..1, (fderiv ℝ β (x + τ • v) w v - fderiv ℝ β (x + τ • v) v w)) +
        (β (x + v) w - β x w) := by
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasFDerivAt β (fderiv ℝ β (x + τ • v)) (x + τ • v) := fun τ hτ =>
    ((hβ.contDiffAt (hW.mem_nhds (hx τ hτ))).differentiableAt (by simp)).hasFDerivAt
  have hl : ContDiff ℝ ∞ fun z : F × ℝ => z.1 + z.2 • v :=
    contDiff_fst.add (contDiff_snd.smul contDiff_const)
  have hf : ContDiffOn ℝ ∞ (fun z : F × ℝ => β (z.1 + z.2 • v) v)
      ((fun z : F × ℝ => z.1 + z.2 • v) ⁻¹' W) :=
    (hβ.comp hl.contDiffOn fun z hz => hz).clm_apply contDiffOn_const
  have hW' := hW.preimage hl.continuous
  refine ⟨_, StarConvexPrimitive.hasFDerivAt_intervalIntegral hW' (hf.of_le (by simp)) hx,
    fun w => ?_⟩
  have hl' : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x + τ • v) v τ := fun τ =>
    (((hasDerivAt_id τ).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hc : ContinuousOn (fun τ : ℝ => fderiv ℝ β (x + τ • v)) (Icc 0 1) :=
    (hβ.continuousOn_fderiv_of_isOpen hW (by simp)).comp
      (continuous_iff_continuousAt.2 fun τ => (hl' τ).continuousAt).continuousOn hx
  have hc' : ∀ u w, IntervalIntegrable (fun τ : ℝ => fderiv ℝ β (x + τ • v) u w) volume 0 1 :=
    fun u w => ((hc.clm_apply continuousOn_const).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun τ : ℝ => β (x + τ • v) w) (f' := fun τ => fderiv ℝ β (x + τ • v) v w) (fun τ hτ =>
      (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp_hasDerivAt τ
        ((hd τ (uIcc_of_le (zero_le_one' ℝ) ▸ hτ)).comp_hasDerivAt τ (hl' τ))) (hc' v w)
  simp only [one_smul, zero_smul, add_zero] at h2
  rw [intervalIntegral.integral_sub (hc' w v) (hc' v w), h2, sub_add_cancel,
    ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    have h4 : HasFDerivAt (fun z : F × ℝ => z.1 + z.2 • v)
        (ContinuousLinearMap.fst ℝ F ℝ + (ContinuousLinearMap.snd ℝ F ℝ).smulRight v) (x, τ) :=
      hasFDerivAt_fst.add (hasFDerivAt_snd.smul_const v)
    have h5 := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (x, τ)
      (HasFDerivAt.comp (x, τ) (hd τ (uIcc_of_le (zero_le_one' ℝ) ▸ hτ)) h4)
    refine (DFunLike.congr_fun h5.fderiv (w, 0)).trans ?_
    simp
  · exact (((hf.continuousOn_fderiv_of_isOpen hW' (by simp)).comp
      (by fun_prop : Continuous fun τ : ℝ => (x, τ)).continuousOn hx).clm_comp
        continuousOn_const).intervalIntegrable_of_Icc zero_le_one

end FurtherProofs.PropertyP
