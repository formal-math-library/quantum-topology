/-
Integrals against test functions of functions defined on an open set.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Test functions on an open set

For a function defined on an open set and a test function with compact support in it, the
integral is differentiated under the integral sign and integrated by parts; a continuous function
orthogonal to all test functions vanishes on the open set.

## Main results

* `Gauge.AxelrodSinger.fderiv_integral_mul`: the derivative in a parameter.
* `Gauge.AxelrodSinger.integral_fderiv_mul_eq_neg`: integration by parts.
* `Gauge.AxelrodSinger.eq_zero_of_forall_test`: the fundamental lemma.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}

omit [FiniteDimensional ℝ Y] in
/-- The integral of a test function times a function differentiable near its support, differentiated
in a parameter. -/
theorem fderiv_integral_mul [IsFiniteMeasureOnCompacts μ] {U : Set X} (hU : IsOpen U) {O : Set Y}
    (hO : IsOpen O) {f : Y → ℝ} (hf : Continuous f) {C : Set Y} (hC : IsCompact C) (hCO : C ⊆ O)
    {G : X × Y → ℝ} (hG : ContDiffOn ℝ 1 G (U ×ˢ O)) {u : X} (hu : u ∈ U) (v : X) :
    DifferentiableAt ℝ (fun u => ∫ z in C, f z * G (u, z) ∂μ) u ∧
      fderiv ℝ (fun u => ∫ z in C, f z * G (u, z) ∂μ) u v =
        ∫ z in C, f z * fderiv ℝ G (u, z) (v, 0) ∂μ := by
  have h := ParametricSetIntegral.fderiv_setIntegral_apply (μ := μ) hU hO.uniqueDiffOn hC hCO
    hf.continuousOn hG hu v
  simp only [smul_eq_mul] at h
  refine ⟨?_, h.trans (setIntegral_congr_fun hC.isClosed.measurableSet fun z hz => ?_)⟩
  · have := (ParametricSetIntegral.hasFDerivAt_setIntegral (μ := μ) hU hO.uniqueDiffOn hC hCO
      hf.continuousOn hG hu).differentiableAt
    simpa only [smul_eq_mul] using this
  · show f z * fderivWithin ℝ G (U ×ˢ O) (u, z) (v, 0) = f z * fderiv ℝ G (u, z) (v, 0)
    rw [fderivWithin_of_isOpen (hU.prod hO) (mk_mem_prod hu (hCO hz))]

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- A continuous function times a test function is integrable on the support. -/
theorem integrableOn_test_mul [IsFiniteMeasureOnCompacts μ] {O : Set Y} {f : Y → ℝ}
    (hf : Continuous f) {C : Set Y} (hC : IsCompact C) (hCO : C ⊆ O) {R : Y → ℝ}
    (hR : ContinuousOn R O) : IntegrableOn (fun z => f z * R z) C μ :=
  (hf.continuousOn.mul (hR.mono hCO)).integrableOn_compact hC

/-- Integration by parts against a test function supported in the open set. -/
theorem integral_fderiv_mul_eq_neg [μ.IsAddHaarMeasure] {O : Set Y} (hO : IsOpen O) {f : Y → ℝ}
    (hf : ContDiff ℝ ∞ f) {C : Set Y} (hC : IsCompact C) (hCO : C ⊆ O)
    (hfC : ∀ z ∉ C, f z = 0) {G : Y → ℝ} (hG : ContDiffOn ℝ 1 G O) (w : Y) :
    ∫ z in C, fderiv ℝ f z w * G z ∂μ = -∫ z in C, f z * fderiv ℝ G z w ∂μ := by
  classical
  let G' : Y → ℝ := fun z => if z ∈ O then G z else 0
  have hG' : ∀ z ∈ O, G' =ᶠ[𝓝 z] G := fun z hz =>
    eventually_of_mem (hO.mem_nhds hz) fun y hy => if_pos hy
  have hts : tsupport f ⊆ C := closure_minimal (fun z hz => by_contra fun h => hz (hfC z h))
    hC.isClosed
  have hh : ContDiff ℝ 1 fun z => f z * G' z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ O
    · exact (hf.of_le (by simp)).contDiffAt.mul
        ((hG.contDiffAt (hO.mem_nhds hz)).congr_of_eventuallyEq (hG' z hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds fun h =>
        hz (hCO (hts h))) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have hsupp : HasCompactSupport fun z => f z * G' z :=
    HasCompactSupport.mono (hC.of_isClosed_subset (isClosed_tsupport f) hts)
      fun z hz h0 => hz (by simp [h0])
  have hzero : ∫ z, fderiv ℝ (fun z => f z * G' z) z w ∂μ = 0 := by
    have hc : Continuous fun z => fderiv ℝ (fun z => f z * G' z) z w :=
      (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
      (f := fun _ : Y => (1 : ℝ)) (g := fun z => f z * G' z) (v := w) (by simp)
      (by simpa using hc.integrable_of_hasCompactSupport (hsupp.fderiv_apply ℝ w))
      (by simpa using hh.continuous.integrable_of_hasCompactSupport hsupp)
      (fun _ _ => differentiableAt_const _) fun x _ => hh.differentiable one_ne_zero x
    simpa using key
  have hd : ∀ z, fderiv ℝ (fun z => f z * G' z) z w =
      C.indicator (fun z => fderiv ℝ f z w * G z + f z * fderiv ℝ G z w) z := fun z => by
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
      have hmul : (fun z => f z * G' z) =ᶠ[𝓝 z] fun z => f z * G z :=
        (hG' z (hCO hz)).mono fun y hy => by simp [hy]
      rw [hmul.fderiv_eq, fderiv_fun_mul (hf.differentiable (by simp) z)
        ((hG.contDiffAt (hO.mem_nhds (hCO hz))).differentiableAt one_ne_zero)]
      simp [mul_comm, add_comm]
    · rw [indicator_of_notMem hz]
      have h0 : (fun z => f z * G' z) =ᶠ[𝓝 z] fun _ => 0 :=
        eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hz) fun y hy => by simp [hfC y hy]
      simp [h0.fderiv_eq]
  simp only [hd, integral_indicator hC.isClosed.measurableSet] at hzero
  have hcG : ContinuousOn G C := hG.continuousOn.mono hCO
  have hcD : ContinuousOn (fun z => fderiv ℝ G z w) C :=
    ((hG.continuousOn_fderiv_of_isOpen hO le_rfl).mono hCO).clm_apply continuousOn_const
  have i1 : IntegrableOn (fun z => fderiv ℝ f z w * G z) C μ :=
    ((((hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.mul hcG).integrableOn_compact hC
  have i2 : IntegrableOn (fun z => f z * fderiv ℝ G z w) C μ :=
    (hf.continuous.continuousOn.mul hcD).integrableOn_compact hC
  rw [integral_add i1 i2] at hzero
  linarith

/-- A continuous function orthogonal to the test functions supported in an open set vanishes
there. -/
theorem eq_zero_of_forall_test [μ.IsAddHaarMeasure] {O : Set Y} (hO : IsOpen O) {R : Y → ℝ}
    (hR : ContinuousOn R O)
    (h : ∀ (f : Y → ℝ) (C : Set Y), ContDiff ℝ ∞ f → IsCompact C → C ⊆ O → (∀ z ∉ C, f z = 0) →
      ∫ z in C, f z * R z ∂μ = 0) {z : Y} (hz : z ∈ O) : R z = 0 := by
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (f := R)
    (hR.locallyIntegrableOn hO.measurableSet) fun f hf hfc hfO => by
      have h0 : ∀ y ∉ tsupport f, f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
        fun y hy => by simp [h0 y hy]]
      simpa only [smul_eq_mul] using h f (tsupport f) hf hfc hfO h0
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq (f := R) (g := fun _ => (0 : ℝ))
    ((ae_restrict_iff' hO.measurableSet).2 hae) hO hR continuousOn_const hz

end Gauge.AxelrodSinger

end
