/-
Oscillatory integrals that vanish for small frequencies, and curves with the same frequencies.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Frequencies

An oscillatory integral with a bounded phase is an analytic function of the frequency.  The points
of a closed curve are determined by the oscillatory integrals along it.

## Main results

* `FurtherProofs.MonopoleKnot.integral_cos_sin_eq_zero`: small frequencies suffice.
* `FurtherProofs.MonopoleKnot.exists_forall_eq_of_integral_cos_eq`: the points of a curve.
-/

open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter Real

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Analytic

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {y m w : S → ℝ} {R r τ₀ : ℝ}

/-- An oscillatory integral is an entire function of the frequency. -/
private theorem differentiable_integral_exp (hy : AEStronglyMeasurable y μ) (hR : ∀ s, |y s| ≤ R)
    (hm : Integrable m μ) :
    Differentiable ℂ fun z : ℂ => ∫ s, m s * Complex.exp (z * (y s * Complex.I)) ∂μ := by
  intro z₀
  have hy' : AEStronglyMeasurable (fun s => (y s : ℂ) * Complex.I) μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hy).mul_const _
  have he (z : ℂ) : AEStronglyMeasurable (fun s => Complex.exp (z * (y s * Complex.I))) μ :=
    Complex.continuous_exp.comp_aestronglyMeasurable (hy'.const_mul z)
  have hm' : AEStronglyMeasurable (fun s => (m s : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hm.1
  have h1 (s : S) : ‖(y s : ℂ) * Complex.I‖ ≤ R := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact hR s
  have h2 {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (s : S) :
      ‖Complex.exp (z * (y s * Complex.I))‖ ≤ Real.exp (B * R) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact mul_le_mul hz (h1 s) (norm_nonneg _) ((norm_nonneg z).trans hz)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (F' := fun z s => m s * (Complex.exp (z * (y s * Complex.I)) * (y s * Complex.I)))
    (bound := fun s => ‖m s‖ * (Real.exp ((‖z₀‖ + 1) * R) * R)) (.of_forall fun z => hm'.mul (he z))
    ?_ (hm'.mul ((he z₀).mul hy')) (ae_of_all _ fun s z hz => ?_) (hm.norm.mul_const _)
    (ae_of_all _ fun s z _ => ?_)).2.differentiableAt
  · exact hm.ofReal.mul_bdd (he z₀) (ae_of_all _ (h2 le_rfl))
  · rw [norm_mul, norm_mul, Complex.norm_real]
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h3 := norm_sub_norm_le z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h2 hz' s) (h1 s) (norm_nonneg _)
      (Real.exp_pos _).le) (norm_nonneg _)
  · exact ((hasDerivAt_mul_const _).cexp).const_mul _

/-- **An oscillatory integral with a bounded phase** vanishes for all frequencies if it does so for
small ones. -/
theorem integral_cos_sin_eq_zero (hy : AEStronglyMeasurable y μ) (hR : ∀ s, |y s| ≤ R)
    (hm : Integrable m μ) (hw : Integrable w μ) (hτ₀ : 0 < τ₀) (h : ∀ τ ∈ Icc 0 τ₀,
      ∫ s, m s * cos (τ * y s + r) - τ * w s * sin (τ * y s + r) ∂μ = 0) (τ : ℝ) :
    ∫ s, m s * cos (τ * y s + r) - τ * w s * sin (τ * y s + r) ∂μ = 0 := by
  set Φ : ℂ → ℂ := fun z => Complex.exp (r * Complex.I) *
    (∫ s, m s * Complex.exp (z * (y s * Complex.I)) ∂μ +
      Complex.I * z * ∫ s, w s * Complex.exp (z * (y s * Complex.I)) ∂μ)
  have hΦ : Differentiable ℂ Φ := (differentiable_const _).mul
    ((differentiable_integral_exp hy hR hm).add
      (((differentiable_const _).mul differentiable_id).mul (differentiable_integral_exp hy hR hw)))
  have h1 (τ : ℝ) : (Φ τ).re =
      ∫ s, m s * cos (τ * y s + r) - τ * w s * sin (τ * y s + r) ∂μ := by
    have h4 (s : S) : ((τ * y s : ℝ) : ℂ) * Complex.I = τ * (y s * Complex.I) := by
      push_cast
      ring
    have h5 {f : S → ℝ} (hf : Integrable f μ) :
        Integrable (fun s => f s * Complex.exp (τ * (y s * Complex.I))) μ := by
      refine hf.ofReal.mul_bdd (c := 1) ?_ (ae_of_all _ fun s => ?_)
      · exact Complex.continuous_exp.comp_aestronglyMeasurable
          (((Complex.continuous_ofReal.comp_aestronglyMeasurable hy).mul_const _).const_mul _)
      · rw [← h4, Complex.norm_exp_ofReal_mul_I]
    have h6 : Φ τ = ∫ s, Complex.exp (r * Complex.I) *
        (m s * Complex.exp (τ * (y s * Complex.I)) + Complex.I * τ *
          (w s * Complex.exp (τ * (y s * Complex.I)))) ∂μ := by
      rw [integral_const_mul, integral_add (h5 hm) ((h5 hw).const_mul _), integral_const_mul]
    rw [h6]
    refine (Complex.reCLM.integral_comp_comm
      (((h5 hm).add ((h5 hw).const_mul _)).const_mul _)).symm.trans (integral_congr_ae
        (ae_of_all _ fun s => ?_))
    have h7 : Complex.exp (r * Complex.I) * Complex.exp (τ * (y s * Complex.I)) =
        Complex.exp ((τ * y s + r : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← h4]
      push_cast
      ring_nf
    have h8 : Complex.exp (r * Complex.I) *
        (m s * Complex.exp (τ * (y s * Complex.I)) + Complex.I * τ *
          (w s * Complex.exp (τ * (y s * Complex.I)))) = (m s + (τ * w s : ℝ) * Complex.I) *
            Complex.exp ((τ * y s + r : ℝ) * Complex.I) := by
      rw [← h7]
      push_cast
      ring
    refine (congrArg Complex.re h8).trans ?_
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  have h2 : AnalyticOnNhd ℝ (fun τ : ℝ => (Φ τ).re) univ := fun τ _ =>
    (Complex.reCLM.analyticAt _).comp ((hΦ.analyticAt _).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt τ))
  have h3 : (fun τ : ℝ => (Φ τ).re) =ᶠ[𝓝 (τ₀ / 2)] 0 := by
    filter_upwards [Icc_mem_nhds (half_pos hτ₀) (half_lt_self hτ₀)] with τ hτ
    exact (h1 τ).trans (h τ hτ)
  exact (h1 τ).symm.trans (h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) h3 (mem_univ τ))

end Analytic

/-- **The points of a closed curve** in the dual of a vector space are determined by the oscillatory
integrals along it. -/
theorem exists_forall_eq_of_integral_cos_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {y z : V →ₗ[ℝ] ℝ → ℝ} (hy : ∀ v, Continuous (y v)) (hz : ∀ v, Continuous (z v))
    (h : ∀ v r, ∫ α in Icc (-π) π, cos (y v α + r) = ∫ α in Icc (-π) π, cos (z v α + r)) {α₀ : ℝ}
    (hα₀ : α₀ ∈ Icc (-π) π) : ∃ α ∈ Icc (-π) π, ∀ v, y v α = z v α₀ := by
  suffices hF : ∀ F : Finset V, (Icc (-π) π ∩ ⋂ v ∈ F, {α | y v α = z v α₀}).Nonempty by
    obtain ⟨α, hα, hv⟩ := isCompact_Icc.inter_iInter_nonempty _
      (fun v => isClosed_eq (hy v) continuous_const) hF
    exact ⟨α, hα, mem_iInter.1 hv⟩
  intro F
  set Y : ℝ → EuclideanSpace ℝ F := fun α => WithLp.toLp 2 fun v => y v α
  set Z : ℝ → EuclideanSpace ℝ F := fun α => WithLp.toLp 2 fun v => z v α
  have hY : Continuous Y := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v => hy v)
  have hZ : Continuous Z := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v => hz v)
  set μ := volume.restrict (Icc (-π) π)
  have h1 : μ.map Y = μ.map Z := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    have hc : Continuous fun p : EuclideanSpace ℝ F => Complex.exp (⟪p, ξ⟫ * Complex.I) := by
      fun_prop
    rw [charFun_apply, charFun_apply, integral_map hY.aemeasurable hc.aestronglyMeasurable,
      integral_map hZ.aemeasurable hc.aestronglyMeasurable]
    set v := ∑ w : F, ξ w • (w : V)
    have h2 (x : V →ₗ[ℝ] ℝ → ℝ) (α : ℝ) :
        ⟪(WithLp.toLp 2 fun w : F => x w α : EuclideanSpace ℝ F), ξ⟫ = x v α := by
      rw [PiLp.inner_apply, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun w _ => by simp
    have h3 {x : V →ₗ[ℝ] ℝ → ℝ} (hx : ∀ v, Continuous (x v)) :
        ∫ α, Complex.exp (x v α * Complex.I) ∂μ = (∫ α, cos (x v α + 0) ∂μ : ℝ) +
          (∫ α, cos (x v α + -(π / 2)) ∂μ : ℝ) * Complex.I := by
      have h4 (r : ℝ) : Integrable (fun α => (cos (x v α + r) : ℂ)) μ :=
        (Complex.continuous_ofReal.comp
          (continuous_cos.comp ((hx v).add continuous_const))).integrableOn_Icc
      rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
        ← integral_add (h4 _) ((h4 _).mul_const _)]
      refine integral_congr_ae (ae_of_all _ fun α => ?_)
      show Complex.exp (x v α * Complex.I) = (cos (x v α + 0) : ℝ) +
        (cos (x v α + -(π / 2)) : ℝ) * Complex.I
      rw [← sub_eq_add_neg, cos_sub_pi_div_two, add_zero, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    simp only [Y, Z, h2, h3 hy, h3 hz]
    rw [h, h]
  have h2 : Z α₀ ∈ Y '' Icc (-π) π := by
    by_contra hn
    have hK : IsOpen (Y '' Icc (-π) π)ᶜ := (isCompact_Icc.image hY).isClosed.isOpen_compl
    have h3 : μ (Z ⁻¹' (Y '' Icc (-π) π)ᶜ) = 0 := by
      rw [← Measure.map_apply hZ.measurable hK.measurableSet, ← h1,
        Measure.map_apply hY.measurable hK.measurableSet,
        Measure.restrict_apply (hK.preimage hY).measurableSet]
      refine measure_mono_null (fun α hα => ?_) measure_empty
      exact hα.1 (mem_image_of_mem Y hα.2)
    have h4 : (Z ⁻¹' (Y '' Icc (-π) π)ᶜ ∩ Ioo (-π) π).Nonempty := by
      rw [← closure_Ioo (by linarith [pi_pos] : -π ≠ π)] at hα₀
      exact mem_closure_iff.1 hα₀ _ (hK.preimage hZ) hn
    refine ((hK.preimage hZ).inter isOpen_Ioo).measure_pos volume h4 |>.ne' ?_
    refine measure_mono_null (inter_subset_inter_right _ Ioo_subset_Icc_self) ?_
    rwa [Measure.restrict_apply (hK.preimage hZ).measurableSet] at h3
  obtain ⟨α, hα, hα'⟩ := h2
  refine ⟨α, hα, mem_iInter₂.2 fun v hv => ?_⟩
  exact congrFun (congrArg WithLp.ofLp hα') ⟨v, hv⟩

end FurtherProofs.MonopoleKnot
