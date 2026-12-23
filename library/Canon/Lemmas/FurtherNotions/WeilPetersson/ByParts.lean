import Canon.FurtherNotions.WeilPetersson
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts on the upper half-plane

The derivative by `z̄` of a function on the upper half-plane, which `beltrami` takes, satisfies the
product rule and is transported by the Möbius transformations.  If the function has compact support,
then the integral of its derivative is zero.

## Main results

* `FurtherNotions.WeilPetersson.beltrami_comp_smul`: the derivative in another coordinate.
* `FurtherNotions.WeilPetersson.integral_beltrami_eq_zero`: integration by parts.
-/

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups Topology ComplexConjugate

namespace FurtherNotions.WeilPetersson

variable {f h : ℍ → ℂ} {z : ℍ}

/-! ### Rules for the derivative -/

/-- A holomorphic function has the derivative zero. -/
theorem beltrami_eq_zero (hf : DifferentiableAt ℂ (f ∘ ofComplex) z) : beltrami f z = 0 := by
  rw [beltrami, hf.fderiv_restrictScalars ℝ]
  have h : fderiv ℂ (f ∘ ofComplex) z Complex.I =
      Complex.I * fderiv ℂ (f ∘ ofComplex) z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_restrictScalars', h]
  linear_combination (fderiv ℂ (f ∘ ofComplex) z 1 / 2) * Complex.I_mul_I

/-- The product rule. -/
theorem beltrami_mul (hf : DifferentiableAt ℝ (f ∘ ofComplex) z)
    (hh : DifferentiableAt ℝ (h ∘ ofComplex) z) :
    beltrami (fun z => f z * h z) z = f z * beltrami h z + h z * beltrami f z := by
  have e : (fun z => f z * h z) ∘ ofComplex =
      fun ζ => (f ∘ ofComplex) ζ * (h ∘ ofComplex) ζ := rfl
  rw [beltrami, e, fderiv_fun_mul hf hh, beltrami, beltrami]
  simp only [Function.comp_apply, ofComplex_apply, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative in the coordinate of `g`. -/
theorem beltrami_comp_smul (g : SL(2, ℝ))
    (hf : DifferentiableAt ℝ (f ∘ ofComplex) (g • z : ℍ)) :
    beltrami (fun z => f (g • z)) z = beltrami f (g • z) / conj (denom g z) ^ 2 := by
  have hm := (hasStrictDerivAt_smul (g := (g : GL (Fin 2) ℝ)) (by simp) z).hasDerivAt
  have h1 : (g : GL (Fin 2) ℝ).val.det = 1 := g.det_coe
  rw [h1, Complex.ofReal_one] at hm
  have hz : ((g • z : ℍ) : ℂ) = (g • ofComplex (z : ℂ) : ℍ) := by rw [ofComplex_apply]
  set a : ℂ := 1 / denom g z ^ 2 with ha
  rw [hz] at hf
  have h2 := hf.hasFDerivAt.comp (z : ℂ) (hm.hasFDerivAt.restrictScalars ℝ)
  have e : (f ∘ ofComplex) ∘ (fun ζ => ((g • ofComplex ζ : ℍ) : ℂ)) =
      (fun z => f (g • z)) ∘ ofComplex := by
    funext ζ
    simp only [Function.comp_apply, ofComplex_apply]
  change HasFDerivAt ((f ∘ ofComplex) ∘ (fun ζ => ((g • ofComplex ζ : ℍ) : ℂ))) _ _ at h2
  rw [e, ← hz] at h2
  rw [beltrami, h2.fderiv, beltrami]
  set L := fderiv ℝ (f ∘ ofComplex) ((g • z : ℍ) : ℂ)
  have hL : ∀ v : ℂ, L v = v.re * L 1 + v.im * L Complex.I := fun v => by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hc : conj a = 1 / conj (denom g z) ^ 2 := by
    rw [ha]
    simp
  have hc' : conj a = a.re - a.im * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp
  have h3 : ∀ v : ℂ, (L ∘L (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) v =
      L (v * a) := fun v => by simp
  rw [div_eq_mul_one_div _ (conj (denom g z) ^ 2), ← hc, hc', h3, h3, hL (1 * a),
    hL (Complex.I * a)]
  simp
  linear_combination (a.im * L Complex.I / 2) * Complex.I_sq

/-! ### Integrals -/

/-- An integral over the upper half-plane in the coordinates of `ℂ`. -/
theorem integral_mul_im_sq (h : ℂ → ℂ) :
    ∫ z : ℍ, h z * z.im ^ 2 = ∫ ζ in {ζ : ℂ | 0 < ζ.im}, h ζ := by
  rw [volume_def, integral_withDensity_eq_integral_smul]
  · have : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict upperHalfPlaneSet) :=
      ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap, range_coe]⟩
    change _ = ∫ ζ in upperHalfPlaneSet, h ζ
    rw [← this.integral_comp measurableEmbedding_coe]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hz : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
    simp [NNReal.smul_def]
    field_simp
  · refine (Continuous.pow (.div₀ continuous_const ?_ ?_) _).measurable
    · exact UpperHalfPlane.continuous_im.subtype_mk _
    · exact fun z => NNReal.ne_iff.mp z.im_ne_zero

/-- The integral of a derivative of a function on `ℂ` with compact support. -/
theorem integral_fderiv_eq_zero {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F)
    (v : ℂ) : Integrable (fun ζ => fderiv ℝ F ζ v) ∧ ∫ ζ, fderiv ℝ F ζ v = 0 := by
  have hi : Integrable (fun ζ => fderiv ℝ F ζ v) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ : ℂ => (1 : ℂ)) (g := F) (v := v) (by simp) (by simpa using hi)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hs) (by simp)
    (fun ζ _ => (hF.differentiable one_ne_zero) ζ)
  exact ⟨hi, by simpa using h⟩

/-- **Integration by parts on the upper half-plane**: the derivative by `z̄` of a function with
compact support has the integral zero. -/
theorem integral_beltrami_eq_zero (hf : ContDiffOn ℝ 1 (f ∘ ofComplex) {z | 0 < z.im})
    (hs : HasCompactSupport f) : ∫ z : ℍ, beltrami f z * z.im ^ 2 = 0 := by
  classical
  let F : ℂ → ℂ := fun ζ => if 0 < ζ.im then f (ofComplex ζ) else 0
  set K : Set ℂ := UpperHalfPlane.coe '' tsupport f with hK
  have hKc : IsCompact K := hs.isCompact.image continuous_coe
  have hFK : ∀ ζ ∉ K, F ζ = 0 := fun ζ hζ => by
    by_cases h : 0 < ζ.im
    · rw [show F ζ = f (ofComplex ζ) from if_pos h]
      by_contra h0
      refine hζ ⟨ofComplex ζ, subset_tsupport f h0, ?_⟩
      rw [ofComplex_apply_of_im_pos h]
    · exact if_neg h
  have hFH : ∀ z : ℍ, F =ᶠ[𝓝 (z : ℂ)] f ∘ ofComplex := fun z => by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact if_pos hw
  have hFs : HasCompactSupport F := HasCompactSupport.intro hKc hFK
  have hF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun ζ => by
    by_cases h : 0 < ζ.im
    · exact (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds h)).congr_of_eventuallyEq
        (hFH ⟨ζ, h⟩)
    · have hζ : ζ ∉ K := by
        rintro ⟨z, -, rfl⟩
        exact h z.im_pos
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hζ] with w hw
      exact hFK w hw
  let h : ℂ → ℂ := fun ζ => (fderiv ℝ F ζ 1 + Complex.I * fderiv ℝ F ζ Complex.I) / 2
  have hh : ∀ z : ℍ, beltrami f z = h z := fun z => by
    rw [beltrami, ← (hFH z).fderiv_eq]
  have h0 : ∀ ζ, ζ ∉ K → h ζ = 0 := fun ζ hζ => by
    have : F =ᶠ[𝓝 ζ] fun _ => 0 := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hζ] with w hw
      exact hFK w hw
    simp [h, this.fderiv_eq]
  obtain ⟨i1, e1⟩ := integral_fderiv_eq_zero hF hFs 1
  obtain ⟨i2, e2⟩ := integral_fderiv_eq_zero hF hFs Complex.I
  simp only [hh]
  rw [integral_mul_im_sq, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_div,
    integral_add i1 (i2.const_mul _), integral_const_mul, e1, e2, mul_zero, add_zero, zero_div]
  refine fun ζ hζ => h0 ζ ?_
  rintro ⟨z, -, rfl⟩
  exact hζ z.im_pos

end FurtherNotions.WeilPetersson
