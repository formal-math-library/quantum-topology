/-
The Dirichlet integral of a function on the strip away from the bands about its edges.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeStokes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Dirichlet integral off the bands of the edges

Let each edge of a function on the strip be on the imaginary axis or in the band `|Im w| ≤ h`.  The
integral of the Jacobian with a weight that depends on the imaginary part and vanishes on the band
is then zero.  So where the function is outside `|Im w| < 2 h` its Dirichlet integral is at most the
square integral of `∂F/∂s + i ∂F/∂t`, whatever the area of the part in the band.

## Main results

* `FurtherProofs.NeckTriangles.lintegral_sqLength_off_band_le`: the statement.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Pinch

/-- A smooth weight on the line: zero for `|y| ≤ h` and one for `2 h ≤ |y|`. -/
def bandWeight (h y : ℝ) : ℝ := Real.smoothTransition ((y ^ 2 - h ^ 2) / (3 * h ^ 2))

section Weight

variable {h : ℝ} (hh : 0 < h)

/-- The weight is smooth. -/
theorem contDiff_bandWeight (h : ℝ) : ContDiff ℝ ∞ (bandWeight h) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

/-- It vanishes on the band. -/
theorem bandWeight_eq_zero (h : ℝ) {y : ℝ} (hy : |y| ≤ h) : bandWeight h y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have := sq_le_sq' (abs_le.1 hy |>.1) (abs_le.1 hy).2
  exact sub_nonpos.2 this

include hh in
/-- It is one outside twice the band. -/
theorem bandWeight_eq_one {y : ℝ} (hy : 2 * h ≤ |y|) : bandWeight h y = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
  have := pow_le_pow_left₀ (by positivity) hy 2
  rw [sq_abs] at this
  linarith

end Weight

/-- The map of the plane that multiplies the real part by the weight of the imaginary part. -/
def bandMap (h : ℝ) (w : ℂ) : ℂ := ((w.re * bandWeight h w.im : ℝ) : ℂ) + (w.im : ℂ) * Complex.I

@[simp] theorem bandMap_re (h : ℝ) (w : ℂ) : (bandMap h w).re = w.re * bandWeight h w.im := by
  simp [bandMap]

@[simp] theorem bandMap_im (h : ℝ) (w : ℂ) : (bandMap h w).im = w.im := by
  simp [bandMap]

/-- This map is smooth. -/
theorem contDiff_bandMap (h : ℝ) : ContDiff ℝ ∞ (bandMap h) :=
  (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.mul
    ((contDiff_bandWeight h).comp Complex.imCLM.contDiff))).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

/-- Its derivative. -/
theorem fderiv_bandMap (h : ℝ) (w v : ℂ) :
    (fderiv ℝ (bandMap h) w v).re =
        v.re * bandWeight h w.im + w.re * (deriv (bandWeight h) w.im * v.im) ∧
      (fderiv ℝ (bandMap h) w v).im = v.im := by
  have hd : HasFDerivAt (bandMap h) (fderiv ℝ (bandMap h) w) w :=
    ((contDiff_bandMap h).differentiable (by simp) w).hasFDerivAt
  have hw : HasFDerivAt (fun w : ℂ => w.re * bandWeight h w.im) _ w :=
    Complex.reCLM.hasFDerivAt.mul ((((contDiff_bandWeight h).differentiable (by simp)
      w.im).hasDerivAt).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt)
  have h1 := (Complex.reCLM.hasFDerivAt.comp w hd).unique
    (hw.congr_of_eventuallyEq (Eventually.of_forall fun y => bandMap_re h y))
  have h2 := (Complex.imCLM.hasFDerivAt.comp w hd).unique
    (Complex.imCLM.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => bandMap_im h y))
  refine ⟨?_, by simpa using DFunLike.congr_fun h2 v⟩
  have := DFunLike.congr_fun h1 v
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, add_apply, smul_apply,
    Complex.imCLM_apply, smul_eq_mul] at this
  linarith

variable {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)}

/-- The Jacobian is multiplied by the weight. -/
theorem jacobian_bandMap (h : ℝ) {q : ℝ × ℝ} (hF : DifferentiableAt ℝ F q) :
    jacobian (bandMap h ∘ F) q = bandWeight h (F q).im * jacobian F q := by
  have hd : fderiv ℝ (bandMap h ∘ F) q = (fderiv ℝ (bandMap h) (F q)).comp (fderiv ℝ F q) :=
    fderiv_comp q ((contDiff_bandMap h).differentiable (by simp) _) hF
  simp only [jacobian, partialS, partialT, hd, ContinuousLinearMap.comp_apply,
    (fderiv_bandMap h _ _).1, (fderiv_bandMap h _ _).2]
  ring

/-- **The Dirichlet integral off the band.**  If every edge is on the imaginary axis or within `h`
of the real one, then outside `|Im w| < 2 h` the Dirichlet integral is at most the square integral
of `∂F/∂s + i ∂F/∂t`. -/
theorem lintegral_sqLength_off_band_le (hEf : E.Finite) (hEO : E ⊆ {(0, 0), (1, 0)} ∪ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ)) {h M : ℝ} (hh : 0 < h)
    (hedge : ∀ a t : ℝ, a = 0 ∨ a = 1 → (F (a, t)).re = 0 ∨ |(F (a, t)).im| ≤ h)
    (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    ∫⁻ q in openStrip ∩ {q | 2 * h ≤ |(F q).im|}, ENNReal.ofReal (sqLength F q) ≤
      ∫⁻ q in openStrip, ENNReal.ofReal (‖partialS F q + Complex.I * partialT F q‖ ^ 2) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hOS : openStrip ⊆ S := prod_mono Ioo_subset_Icc_self subset_rfl
  have hOo : IsOpen openStrip := isOpen_Ioo.prod isOpen_univ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨by simp, mem_univ _⟩)
  set ψ : ℝ × ℝ → ℝ := fun q => bandWeight h (F q).im with hψ
  have hψ01 : ∀ q, ψ q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hE0 : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
  have hd : ∀ q ∈ openStrip, q ∉ E → DifferentiableAt ℝ F q := fun q hq hqE =>
    (hsm.contDiffAt (inter_mem (mem_of_superset (hOo.mem_nhds hq) hOS)
      (hEf.isClosed.isOpen_compl.mem_nhds hqE))).differentiableAt (by norm_num)
  have hae : ∀ᵐ q ∂volume.restrict openStrip, q ∈ openStrip ∧ q ∉ E := by
    filter_upwards [ae_restrict_mem hOo.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hE0)] with q h1 h2 using ⟨h1, h2⟩
  -- the weighted Jacobian has integral zero
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    (((contDiff_bandMap h).continuous_fderiv (by simp)).continuousOn)
  have hGfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength (bandMap h ∘ F) q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C₁ ^ 2)) hfin)
      ((lintegral_mono_ae ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
    filter_upwards [hae] with q ⟨hq, hqE⟩
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := hC₁ (F q) (mem_closedBall_zero_iff.2 (hM q (hOS hq)))
    have hdG : fderiv ℝ (bandMap h ∘ F) q = (fderiv ℝ (bandMap h) (F q)).comp (fderiv ℝ F q) :=
      fderiv_comp q ((contDiff_bandMap h).differentiable (by simp) _) (hd q hq hqE)
    have hle : ∀ v : ℝ × ℝ, ‖fderiv ℝ (bandMap h ∘ F) q v‖ ^ 2 ≤ C₁ ^ 2 * ‖fderiv ℝ F q v‖ ^ 2 :=
      fun v => by
        rw [hdG, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (bandMap h) (F q)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) 2
    rw [sqLength, sqLength, mul_add]
    exact add_le_add (hle _) (hle _)
  obtain ⟨C, -, hC⟩ := exists_abs_integral_jacobian_le
  have hzero : ∫ q in openStrip, ψ q * jacobian F q = 0 := by
    have h1 := hC hEf hEO ((contDiff_bandMap h).continuous.comp_continuousOn hc)
      (((contDiff_bandMap h).of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn hsm)
      (A := fun _ _ => 0) (ε := 0) (M := M + M) (fun a t ha _ x hx => by
        have h0 : (fun r => (bandMap h (F (a, r))).re) = fun _ => 0 := funext fun r => by
          rw [bandMap_re]
          rcases hedge a r ha with h0 | h0
          · rw [h0, zero_mul]
          · rw [bandWeight_eq_zero h h0, mul_zero]
        simp only [Function.comp_apply, h0] at hx
        rw [hx.unique (hasDerivAt_const t 0), mul_zero]
        exact hasDerivAt_const t 0) (by simp) (fun q hq => ?_) hGfin
    · rw [mul_zero, abs_nonpos_iff] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [hae] with q ⟨hq, hqE⟩ using (jacobian_bandMap h (hd q hq hqE)).symm
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · rw [Function.comp_apply, bandMap_re, abs_mul, abs_of_nonneg (hψ01 q).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hψ01 q).2).trans
          ((Complex.abs_re_le_norm _).trans (hM q hq))
      · rw [Function.comp_apply, bandMap_im]
        exact (Complex.abs_im_le_norm _).trans (hM q hq)
  -- the integrals
  have hG := integrableOn_sqLength hfin
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hJ : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  have hψm : AEStronglyMeasurable ψ (volume.restrict openStrip) :=
    (((contDiff_bandWeight h).continuous.comp Complex.continuous_im).comp_continuousOn
      (hc.mono hOS)).aestronglyMeasurable hOo.measurableSet
  have hbdd : ∀ᵐ q ∂volume.restrict openStrip, ‖ψ q‖ ≤ 1 := Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 q).1]
    exact (hψ01 q).2
  have hψG : IntegrableOn (fun q => ψ q * sqLength F q) openStrip := hG.bdd_mul hψm hbdd
  have hψJ : IntegrableOn (fun q => ψ q * jacobian F q) openStrip := hJ.bdd_mul hψm hbdd
  have hdb : IntegrableOn (fun q => sqLength F q - 2 * jacobian F q) openStrip :=
    hG.sub (hJ.const_mul 2)
  have hset : MeasurableSet (openStrip ∩ {q | 2 * h ≤ |(F q).im|}) := by
    have h1 : openStrip ∩ {q | 2 * h ≤ |(F q).im|} =
        openStrip \ (openStrip ∩ F ⁻¹' {w | |w.im| < 2 * h}) := by
      ext q
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, not_and, not_lt]
      exact and_congr_right fun hq => ⟨fun h _ => h, fun h => h hq⟩
    rw [h1]
    exact hOo.measurableSet.diff ((hc.mono hOS).isOpen_inter_preimage hOo
      (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  calc _ ≤ ∫⁻ q in openStrip ∩ {q | 2 * h ≤ |(F q).im|}, ENNReal.ofReal (ψ q * sqLength F q) :=
        setLIntegral_mono' hset fun q hq => by
          rw [hψ]
          simp only
          rw [bandWeight_eq_one hh hq.2, one_mul]
    _ ≤ ∫⁻ q in openStrip, ENNReal.ofReal (ψ q * sqLength F q) :=
        lintegral_mono_set inter_subset_left
    _ = ENNReal.ofReal (∫ q in openStrip, ψ q * (sqLength F q - 2 * jacobian F q)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hψG (Eventually.of_forall fun q =>
          mul_nonneg (hψ01 q).1 (sqLength_nonneg F q))]
        congr 1
        rw [← sub_zero (∫ q in openStrip, ψ q * sqLength F q), ← mul_zero 2, ← hzero,
          ← integral_const_mul, ← integral_sub hψG (hψJ.const_mul 2)]
        exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    _ ≤ ENNReal.ofReal (∫ q in openStrip, (sqLength F q - 2 * jacobian F q)) := by
        refine ENNReal.ofReal_le_ofReal (integral_mono (hdb.bdd_mul hψm hbdd) hdb fun q => ?_)
        exact mul_le_of_le_one_left ((sq_nonneg _).trans_eq (norm_sq_dbar F q)) (hψ01 q).2
    _ = _ := by
        simp only [norm_sq_dbar]
        exact ofReal_integral_eq_lintegral_ofReal hdb (Eventually.of_forall fun q =>
          (sq_nonneg _).trans_eq (norm_sq_dbar F q))

end FurtherProofs.NeckTriangles

end
