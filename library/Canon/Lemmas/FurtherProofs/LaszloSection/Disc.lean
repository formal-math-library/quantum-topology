/-
Stokes' theorem on a punctured disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Forms on a punctured disc

Two maps are holomorphic on a punctured disc.  After they are cut off near the centre, the integral
over the disc of the pairing of their differentials is the residue of the pairing of the one with
the differential of the other.

## Main definition

* `FurtherProofs.LaszloSection.pairDensity`: the density of the pairing of two differentials.

## Main result

* `FurtherProofs.LaszloSection.setIntegral_pairDensity`
-/

open Complex MeasureTheory Metric Set Filter Topology StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace FurtherProofs.LaszloSection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The density of `b(dP ∧ dQ)`. -/
def pairDensity (b : V →L[ℂ] V →L[ℂ] ℂ) (P Q : ℂ → V) (z : ℂ) : ℂ :=
  b (fderiv ℝ P z 1) (fderiv ℝ Q z I) - b (fderiv ℝ P z I) (fderiv ℝ Q z 1)

variable {b : V →L[ℂ] V →L[ℂ] ℂ} {α β : ℂ → V} {κ : ℂ → ℂ} {c z : ℂ} {r R : ℝ}

/-- The real derivative of a holomorphic map times a cut-off. -/
theorem fderiv_cutoff_smul (hκ : DifferentiableAt ℝ κ z) (hα : DifferentiableAt ℂ α z) (v : ℂ) :
    fderiv ℝ (fun z => (1 - κ z) • α z) z v =
      -fderiv ℝ κ z v • α z + ((1 - κ z) * v) • deriv α z := by
  have h1 := (hκ.hasFDerivAt.const_sub 1).smul (hα.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h2 : fderiv ℝ (fun z => (1 - κ z) • α z) z v = _ := congrArg (· v) h1.fderiv
  rw [h2]
  simp [mul_smul, add_comm]

/-- The density of two holomorphic maps times a cut-off. -/
theorem pairDensity_cutoff (hκ : DifferentiableAt ℝ κ z) (hα : DifferentiableAt ℂ α z)
    (hβ : DifferentiableAt ℂ β z) :
    pairDensity b (fun z => (1 - κ z) • α z) (fun z => (1 - κ z) • β z) z =
      -I * (wirtingerBar (fun z => κ z * (2 - κ z)) z *
        (b (α z) (deriv β z) - b (deriv α z) (β z))) := by
  have h1 : HasFDerivAt (fun z => κ z * (2 - κ z)) _ z :=
    hκ.hasFDerivAt.mul (hκ.hasFDerivAt.const_sub 2)
  have h2 : ∀ v, fderiv ℝ (fun z => κ z * (2 - κ z)) z v = 2 * (1 - κ z) * fderiv ℝ κ z v :=
    fun v => by rw [h1.fderiv]; simp; ring
  rw [pairDensity, wirtingerBar, h2, h2]
  simp only [fderiv_cutoff_smul hκ hα, fderiv_cutoff_smul hκ hβ, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, neg_smul, map_neg, neg_apply]
  linear_combination (1 - κ z) * fderiv ℝ κ z I *
    (b (α z) (deriv β z) - b (deriv α z) (β z)) * I_sq

/-- **Stokes' theorem on a punctured disc.** -/
theorem setIntegral_pairDensity [CompleteSpace V] (hr : 0 < r) (hκ : ContDiff ℝ 1 κ)
    (hκs : tsupport κ ⊆ ball c R)
    (hκ1 : ∀ z ∈ closedBall c r, κ =ᶠ[𝓝 z] fun _ => 1)
    (hα : DifferentiableOn ℂ α (ball c R \ {c})) (hβ : DifferentiableOn ℂ β (ball c R \ {c})) :
    ∫ z in ball c R, pairDensity b (fun z => (1 - κ z) • α z) (fun z => (1 - κ z) • β z) z =
      ∮ z in C(c, r), b (α z) (deriv β z) := by
  have hU : IsOpen (ball c R \ {c}) := isOpen_ball.sdiff isClosed_singleton
  have hκd := hκ.differentiable one_ne_zero
  set χ : ℂ → ℂ := fun z => κ z * (2 - κ z) with hχ
  set f : ℂ → ℂ := fun z => b (α z) (deriv β z) - b (deriv α z) (β z) with hf
  have hχs : tsupport χ ⊆ tsupport κ := tsupport_mul_subset_left
  have hαd : DifferentiableOn ℂ (fun z => b (α z) (deriv β z)) (ball c R \ {c}) :=
    (b.differentiable.comp_differentiableOn hα).clm_apply (hβ.deriv hU)
  have hβd : DifferentiableOn ℂ (fun z => b (deriv α z) (β z)) (ball c R \ {c}) :=
    (b.differentiable.comp_differentiableOn (hα.deriv hU)).clm_apply hβ
  have hsub : sphere c r ⊆ ball c R \ {c} := fun z hz => ⟨hκs (subset_tsupport _ (by
    rw [Function.mem_support, (hκ1 z (sphere_subset_closedBall hz)).self_of_nhds]
    exact one_ne_zero)), fun h => hr.ne (by simpa [mem_singleton_iff.1 h] using hz)⟩
  have h1 := integral_wirtingerBar_mul_of_punctured (χ := χ) (g := f) hr
    (hκ.mul (contDiff_const.sub hκ)) (hχs.trans hκs)
    (fun z hz => (hκ1 z hz).mono fun w hw => by simp only [hχ, hw]; norm_num) (hαd.sub hβd)
  have h2 : ∮ z in C(c, r), (b (α z) (deriv β z) + b (deriv α z) (β z)) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le
      (f := fun z => b (α z) (β z)) fun z hz => ?_
    have h3 := b.hasFDerivAt_of_bilinear
      (hα.differentiableAt (hU.mem_nhds (hsub hz))).hasDerivAt.hasFDerivAt
      (hβ.differentiableAt (hU.mem_nhds (hsub hz))).hasDerivAt.hasFDerivAt
    refine (h3.hasDerivAt.congr_deriv ?_).hasDerivWithinAt
    simp
  have h3 : CircleIntegrable (fun z => b (α z) (deriv β z)) c r :=
    (hαd.continuousOn.mono hsub).circleIntegrable hr.le
  have h4 : CircleIntegrable (fun z => b (deriv α z) (β z)) c r :=
    (hβd.continuousOn.mono hsub).circleIntegrable hr.le
  rw [circleIntegral.integral_add h3 h4] at h2
  rw [hf, circleIntegral.integral_sub h3 h4, ← hf] at h1
  have h5 : ∫ z in ball c R, pairDensity b (fun z => (1 - κ z) • α z)
      (fun z => (1 - κ z) • β z) z = ∫ z in ball c R, -I * (wirtingerBar χ z * f z) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton c)] with z hz hzR
    exact pairDensity_cutoff (hκd z) (hα.differentiableAt (hU.mem_nhds ⟨hzR, hz⟩))
      (hβ.differentiableAt (hU.mem_nhds ⟨hzR, hz⟩))
  rw [h5, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [(wirtinger_of_notMem_tsupport fun h => hz (hκs (hχs h))).2, zero_mul, mul_zero],
    integral_const_mul]
  linear_combination (-1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

end FurtherProofs.LaszloSection
