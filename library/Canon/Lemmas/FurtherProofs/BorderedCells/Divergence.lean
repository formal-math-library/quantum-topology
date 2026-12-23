/-
Integrals of compactly supported functions over open sets of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Divergence and exchange of integrals

Over an open set of the plane the derivatives of a continuously differentiable function that is
zero off a compact subset integrate to zero, and for functions with this support an integral over a
parameter in the unit interval may be exchanged with that over the set.

## Main results

* `FurtherProofs.BorderedCells.setIntegral_fderiv_eq_zero`: the divergence.
* `FurtherProofs.BorderedCells.setIntegral_intervalIntegral_le`: the exchange.
-/

open Set MeasureTheory Filter Topology

noncomputable section

namespace FurtherProofs.BorderedCells

variable {Ω K : Set ℂ}

/-- Off a compact subset of an open set where a function is zero, its extension by zero is as smooth
as the function. -/
theorem contDiff_indicator {F : ℂ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hF0 : ∀ z ∈ Ω, z ∉ K → F z = 0) :
    ContDiff ℝ 1 (Ω.indicator F) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ Ω
  · refine (hF.contDiffAt (hΩ.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hz] with w hw using indicator_of_mem hw _
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKΩ h)] with w hw
    by_cases h : w ∈ Ω
    · rw [indicator_of_mem h, hF0 w h hw]
    · exact indicator_of_notMem h _

/-- **Divergence.**  The derivative in a direction of a function with compact support in an open set
integrates to zero over the set. -/
theorem setIntegral_fderiv_eq_zero {F : ℂ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) (hF0 : ∀ z ∈ Ω, z ∉ K → F z = 0) (v : ℂ) :
    ∫ z in Ω, fderiv ℝ F z v = 0 := by
  set G := Ω.indicator F
  have hG : ContDiff ℝ 1 G := contDiff_indicator hΩ hK hKΩ hF hF0
  have hGs : HasCompactSupport G := HasCompactSupport.intro hK fun z hz => by
    by_cases h : z ∈ Ω
    · exact (indicator_of_mem h _).trans (hF0 z h hz)
    · exact indicator_of_notMem h _
  have hint : Integrable fun z => fderiv ℝ G z v :=
    ((hG.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hGs.fderiv_apply ℝ v)
  have hzero : ∫ z, fderiv ℝ G z v = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℝ)) (g := G) (v := v) (by simp) (by simpa using hint)
      (by simpa using hG.continuous.integrable_of_hasCompactSupport hGs)
      (fun _ _ => differentiableAt_const _) fun z _ => hG.differentiable one_ne_zero z
    simpa using h
  have hout : ∀ z, z ∉ Ω → fderiv ℝ G z v = 0 := fun z hz => by
    have he : G =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKΩ h)] with w hw
      by_cases h : w ∈ Ω
      · exact (indicator_of_mem h _).trans (hF0 w h hw)
      · exact indicator_of_notMem h _
    simp [he.fderiv_eq]
  rw [← hzero, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine setIntegral_congr_fun hΩ.measurableSet fun z hz => ?_
  have he : F =ᶠ[𝓝 z] G := by
    filter_upwards [hΩ.mem_nhds hz] with w hw using (indicator_of_mem hw _).symm
  simp only [he.fderiv_eq]

/-- A continuous function that is zero off a compact subset is integrable over the open set. -/
theorem integrableOn_of_eq_zero {g : ℂ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hg : ContinuousOn g Ω) (hg0 : ∀ z ∈ Ω, z ∉ K → g z = 0) : IntegrableOn g Ω :=
  ((hg.mono hKΩ).integrableOn_compact hK).of_forall_sdiff_eq_zero hΩ.measurableSet
    fun z hz => hg0 z hz.1 hz.2

/-- **Exchange of integrals.**  If the integrals over the set are at most `X` for every parameter in
the unit interval, so is that of the integral over the parameter. -/
theorem setIntegral_intervalIntegral_le {F : ℝ → ℂ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hF : ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Ω))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, z ∉ K → F t z = 0) {X : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, ∫ z in Ω, F t z ≤ X) :
    ∫ z in Ω, ∫ t in (0 : ℝ)..1, F t z ≤ X := by
  have hsub : ∀ g : ℂ → ℝ, (∀ z ∈ Ω, z ∉ K → g z = 0) → ∫ z in Ω, g z = ∫ z in K, g z :=
    fun g hg => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hKΩ
      fun z hz => hg z hz.1 hz.2
  have hint : Integrable (Function.uncurry fun t z => F t z)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (hF.mono (prod_mono subset_rfl hKΩ)).integrableOn_compact (isCompact_Icc.prod hK)
  calc ∫ z in Ω, ∫ t in (0 : ℝ)..1, F t z = ∫ z in K, ∫ t in (0 : ℝ)..1, F t z :=
        hsub _ fun z hz hzK => by
          rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht =>
            hF0 t (by rwa [uIcc_of_le zero_le_one] at ht) z hz hzK]
          simp
    _ = ∫ z in K, ∫ t in Icc (0 : ℝ) 1, F t z := by
        simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    _ = ∫ t in Icc (0 : ℝ) 1, ∫ z in K, F t z := (integral_integral_swap hint).symm
    _ ≤ ∫ _ in Icc (0 : ℝ) 1, X :=
        setIntegral_mono_on hint.integral_prod_left (by simp) measurableSet_Icc fun t ht =>
          (hsub _ (hF0 t ht)).symm.trans_le (hX t ht)
    _ = X := by simp

end FurtherProofs.BorderedCells
