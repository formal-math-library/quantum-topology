/-
The exponential coordinate of the half plane without the origin on a strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Area
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Complex

/-!
# The coordinate of the strip

The strip `[0, 1] × ℝ` is carried to the half plane without the origin by
`(s, t) ↦ exp (π (t + i (1 - s)))`.

## Main definitions

* `ScaledHalfPlane.stripPoint`, `ScaledHalfPlane.stripInv`: the map and its inverse.

## Main results

* `ScaledHalfPlane.map_stripPoint`: the measures correspond.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- The point of the half plane with the coordinates `(s, t)` of the strip. -/
def stripPoint (x : ℝ × ℝ) : ℂ :=
  Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I))

/-- The coordinates in the strip of a point of the half plane. -/
def stripInv (z : ℂ) : ℝ × ℝ :=
  (1 / 2 - (Complex.log (-Complex.I * z)).im / Real.pi, (Complex.log (-Complex.I * z)).re / Real.pi)

private theorem stripPoint_eq (x : ℝ × ℝ) : stripPoint x = Complex.I *
    Complex.exp (Real.pi * x.2 + Real.pi * (1 / 2 - x.1) * Complex.I) := by
  have h : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  calc stripPoint x = Complex.exp (Real.pi / 2 * Complex.I) *
        Complex.exp (Real.pi * x.2 + Real.pi * (1 / 2 - x.1) * Complex.I) := by
        rw [stripPoint, ← Complex.exp_add]
        congr 1
        ring
    _ = _ := by rw [h]

theorem norm_stripPoint (x : ℝ × ℝ) : ‖stripPoint x‖ = Real.exp (Real.pi * x.2) := by
  rw [stripPoint, Complex.norm_exp]
  simp

theorem stripPoint_left (t : ℝ) : stripPoint (0, t) = ((-Real.exp (Real.pi * t) : ℝ) : ℂ) := by
  have h : (Real.pi * (t + (1 - (0 : ℝ)) * Complex.I) : ℂ) =
      Real.pi * t + Real.pi * Complex.I := by
    push_cast
    ring
  rw [stripPoint, h, Complex.exp_add, Complex.exp_pi_mul_I]
  simp

theorem stripPoint_right (t : ℝ) : stripPoint (1, t) = (Real.exp (Real.pi * t) : ℂ) := by
  simp [stripPoint]

theorem stripPoint_mem {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripPoint x ∈ upperHalf \ {0} := by
  refine ⟨?_, Complex.exp_ne_zero _⟩
  have h : (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ).im = Real.pi * (1 - x.1) := by simp
  rw [upperHalf, mem_ofPred_eq, stripPoint, Complex.exp_im, h]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg Real.pi_pos.le (sub_nonneg.2 hx.1.2)
  · exact mul_le_of_le_one_right Real.pi_pos.le (by linarith [hx.1.1])

theorem stripInv_stripPoint {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripInv (stripPoint x) = x := by
  have him : (Real.pi * x.2 + Real.pi * (1 / 2 - x.1) * Complex.I : ℂ).im =
      Real.pi * (1 / 2 - x.1) := by
    have : (1 / 2 - x.1 : ℂ) = ((1 / 2 - x.1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    simp
  have hre : (Real.pi * x.2 + Real.pi * (1 / 2 - x.1) * Complex.I : ℂ).re = Real.pi * x.2 := by
    have : (1 / 2 - x.1 : ℂ) = ((1 / 2 - x.1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    simp
  have h1 : -Complex.I * stripPoint x =
      Complex.exp (Real.pi * x.2 + Real.pi * (1 / 2 - x.1) * Complex.I) := by
    rw [stripPoint_eq, ← mul_assoc]
    simp
  have hπ := Real.pi_pos
  rw [stripInv, h1, Complex.log_exp (by rw [him]; nlinarith [hx.1.2])
    (by rw [him]; nlinarith [hx.1.1]), him, hre]
  ext
  · field_simp
    ring
  · field_simp

theorem stripPoint_stripInv {z : ℂ} (hz : z ≠ 0) : stripPoint (stripInv z) = z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h : (Real.pi * (stripInv z).2 + Real.pi * (1 / 2 - (stripInv z).1) * Complex.I : ℂ) =
      Complex.log (-Complex.I * z) := by
    refine .trans ?_ (Complex.re_add_im (Complex.log (-Complex.I * z)))
    simp only [stripInv]
    push_cast
    field_simp
    ring
  rw [stripPoint_eq, h, Complex.exp_log (by simpa using hz), ← mul_assoc]
  simp

theorem stripInv_mem {z : ℂ} (hz : z ∈ upperHalf) :
    stripInv z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : |(Complex.log (-Complex.I * z)).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im, Complex.abs_arg_le_pi_div_two_iff]
    simpa [upperHalf] using hz
  have hπ := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · rw [stripInv, sub_nonneg, div_le_iff₀ hπ]
    linarith [(abs_le.1 h).2]
  · rw [stripInv, sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hπ]
    linarith [(abs_le.1 h).1]

theorem contDiffAt_stripInv {z : ℂ} (hz : z ∈ upperHalf \ {0}) : ContDiffAt ℝ ∞ stripInv z := by
  have h1 : -Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    have h1 : 0 ≤ z.im := hz.1
    simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im,
      neg_neg, neg_eq_zero] at h
    exact hz.2 (Complex.ext h.2 (le_antisymm h.1 h1))
  have h2 : ContDiffAt ℝ ∞ (fun z => Complex.log (-Complex.I * z)) z :=
    ((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp z (by fun_prop)
  exact (contDiffAt_const.sub (((Complex.imCLM.contDiff).contDiffAt.comp z h2).div_const _)).prodMk
    (((Complex.reCLM.contDiff).contDiffAt.comp z h2).div_const _)

/-- The derivative of the coordinate. -/
theorem hasFDerivAt_stripPoint (x : ℝ × ℝ) :
    HasFDerivAt stripPoint ((Real.pi * stripPoint x) • (Complex.ofRealCLM.comp (.snd ℝ ℝ ℝ) -
      Complex.I • Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ))) x := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1 : ℂ)) (Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ)) x :=
    (Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => (x.2 : ℂ)) (Complex.ofRealCLM.comp (.snd ℝ ℝ ℝ)) x :=
    (Complex.ofRealCLM.comp (.snd ℝ ℝ ℝ)).hasFDerivAt
  have h3 := ((h2.add ((h1.const_sub 1).mul_const Complex.I)).const_mul (Real.pi : ℂ)).cexp
  refine h3.congr_fderiv ?_
  ext <;> simp [stripPoint] <;> ring

theorem contDiff_stripPoint : ContDiff ℝ ∞ stripPoint := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul (h2.add ((contDiff_const.sub h1).mul contDiff_const))).cexp

private theorem map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity fun x => g (f x)).map f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

/-- The measure of the half plane in the coordinate of the logarithm. -/
private theorem map_exp : (volume.restrict {w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi}).map Complex.exp =
    area {0} fun _ => 1 := by
  set S := {w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi}
  have hS : MeasurableSet S := (measurableSet_le measurable_const Complex.measurable_im).inter
    (measurableSet_le Complex.measurable_im measurable_const)
  have hinj : InjOn Complex.exp S := fun x hx y hy h => Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [hx.1, Real.pi_pos]) hx.2 (by linarith [hy.1, Real.pi_pos]) hy.2 h
  have himage : Complex.exp '' S = upperHalf \ ({0} : Finset ℂ) := by
    ext z
    refine ⟨?_, fun hz => ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log (by simpa using hz.2)⟩⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, by simp⟩
      rw [upperHalf, mem_ofPred_eq, Complex.exp_im]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)
    · rw [Complex.log_im, Complex.arg_nonneg_iff]
      exact hz.1
    · rw [Complex.log_im]
      exact Complex.arg_le_pi z
  have hd (w : ℂ) (_ : w ∈ S) : HasFDerivWithinAt Complex.exp
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)) S w := by
    refine ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_fderiv
      ?_
    ext
    simp [mul_comm]
  have hdet (w : ℂ) : |(ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)).det| =
      ‖Complex.exp w‖ ^ 2 := by
    have h : (ContinuousLinearMap.mul ℝ ℂ (Complex.exp w)).det = Algebra.norm ℝ (Complex.exp w) :=
      rfl
    rw [h, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet hd hinj
  have hg : Measurable fun z : ℂ => ENNReal.ofReal (1 ^ 4 * density {0} z) := by
    unfold density
    fun_prop
  rw [himage, restrict_upperHalf_diff] at h
  simp only [hdet] at h
  have hg' : Measurable fun w => ENNReal.ofReal (1 ^ 4 * density {0} (Complex.exp w)) :=
    hg.comp Complex.measurable_exp
  rw [area, ← h, map_withDensity Complex.measurable_exp _ hg, ← withDensity_mul _ (by fun_prop) hg']
  congr 1
  rw [show (fun w => ENNReal.ofReal (‖Complex.exp w‖ ^ 2)) * (fun w => ENNReal.ofReal
    (1 ^ 4 * density {0} (Complex.exp w))) = 1 from ?_, withDensity_one]
  ext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  simp [density]

/-- The measures of the strip and of the half plane correspond. -/
theorem map_stripPoint : (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).map stripPoint =
    ENNReal.ofReal (Real.pi ^ 2)⁻¹ • area {0} fun _ => 1 := by
  set S := {w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} with hSdef
  have hS : MeasurableSet S := (measurableSet_le measurable_const Complex.measurable_im).inter
    (measurableSet_le Complex.measurable_im measurable_const)
  have h1 : MeasurePreserving (fun x : ℝ × ℝ => (x.2 + (1 - x.1) * Complex.I : ℂ)) := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm).comp
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
        ((Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (.id volume)))
    convert h using 1
    · ext x
      simp [Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]
    · exact Measure.volume_eq_prod ℝ ℝ
  have h2 : (volume : Measure (ℝ × ℝ)).map
      (fun x => (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ)) =
      ENNReal.ofReal (Real.pi ^ 2)⁻¹ • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℂ) Real.pi_ne_zero
    rw [Complex.finrank_real_complex, abs_of_pos (by positivity)] at h
    rw [← h]
    conv_rhs => rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
    rfl
  have h3 : (fun x : ℝ × ℝ => (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ)) ⁻¹' S =
      Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    ext x
    have h : (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ).im = Real.pi * (1 - x.1) := by simp
    rw [mem_preimage, hSdef, mem_ofPred_eq, h, mul_nonneg_iff_of_pos_left Real.pi_pos,
      mul_le_iff_le_one_right Real.pi_pos]
    simp [and_comm]
  have h4 : Measurable fun x : ℝ × ℝ => (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ) := by
    fun_prop
  have h5 : stripPoint = Complex.exp ∘ fun x : ℝ × ℝ =>
    (Real.pi * (x.2 + (1 - x.1) * Complex.I) : ℂ) := rfl
  rw [h5, ← Measure.map_map Complex.measurable_exp h4, ← h3, ← Measure.restrict_map h4 hS, h2,
    Measure.restrict_smul, Measure.map_smul, map_exp]

theorem measurable_stripInv : Measurable stripInv := by
  unfold stripInv
  fun_prop

theorem map_stripInv : (area {0} fun _ => 1).map stripInv =
    ENNReal.ofReal (Real.pi ^ 2) • volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : (area {0} fun _ => 1) = ENNReal.ofReal (Real.pi ^ 2) •
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).map stripPoint := by
    rw [map_stripPoint, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  have hae : stripInv ∘ stripPoint =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] id :=
    FloerAnalysis.CR.ae_mem_strip.mono fun x hx => stripInv_stripPoint hx
  rw [h, Measure.map_smul, Measure.map_map measurable_stripInv
    contDiff_stripPoint.continuous.measurable, Measure.map_congr hae, Measure.map_id]

/-- Almost every point of the half plane is that of its coordinates. -/
theorem ae_stripPoint_stripInv : ∀ᵐ z ∂area {0} fun _ => 1, stripPoint (stripInv z) = z := by
  refine (ae_area_iff ⟨by simp, by simp⟩ isWeight_one).2 (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
  exact stripPoint_stripInv hz

end ScaledHalfPlane

end
