/-
Densities on the base of a positive line bundle with a prescribed logarithm.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Density
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Mathlib.RingTheory.Complex

/-!
# The volume of a Kähler metric times a positive function

A smooth measure on the base of a positive line bundle changes with the charts by the square of the
absolute value of the complex Jacobian, as does the determinant of the Levi form of the potentials.
So the volume of the Kähler metric is a smooth measure, and so are its multiples by the positive
functions.

## Main results

* `FurtherTheory.Faithful.PositiveLine.Density.exp_log_eq`: change of charts.
* `FurtherTheory.Faithful.PositiveLine.exists_kahler_density`: the density with the logarithm
  `log det (∂∂̄φ) + Φ` for a smooth function `Φ`.
-/

open MeasureTheory Filter Matrix Manifold
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {n m : ℕ}

/-- The determinant of the Jacobian matrix. -/
theorem det_jacobian (τ : (Fin m → ℂ) → Fin m → ℂ) (z : Fin m → ℂ) :
    (jacobian τ z).det = (fderiv ℂ τ z).det := by
  have h : jacobian τ z = LinearMap.toMatrix' (fderiv ℂ τ z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ) := by
    ext b a
    simp [jacobian, LinearMap.toMatrix'_apply]
  rw [h, LinearMap.det_toMatrix', ContinuousLinearMap.det]

/-- The determinant of the real derivative of a holomorphic map. -/
theorem abs_det_fderiv_eq {τ : (Fin m → ℂ) → Fin m → ℂ} {z : Fin m → ℂ}
    (hτ : DifferentiableAt ℂ τ z) : |(fderiv ℝ τ z).det| = ‖(jacobian τ z).det‖ ^ 2 := by
  rw [hτ.fderiv_restrictScalars ℝ, det_jacobian]
  show |LinearMap.det ((fderiv ℂ τ z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ).restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact (abs_of_nonneg (Complex.normSq_nonneg _)).trans (Complex.normSq_eq_norm_sq _)

/-- A density and its transport by a map that is measurable almost everywhere. -/
theorem withDensity_map_of_aemeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {φ : α → β} (hφ : AEMeasurable φ μ) {f : β → ENNReal} (hf : Measurable f) :
    (μ.map φ).withDensity f = (μ.withDensity (f ∘ φ)).map φ := by
  ext s hs
  have h := hφ.nullMeasurableSet_preimage hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map' (hf.indicator hs).aemeasurable hφ, Measure.map_apply_of_aemeasurable
      (hφ.mono_ac (withDensity_absolutelyContinuous _ _)) hs, withDensity_apply₀ _ h,
    ← lintegral_indicator₀ h]
  rfl

namespace PositiveLine

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} [MeasurableSpace M] [BorelSpace M]

/-- The measure of a set in a chart. -/
theorem Density.measure_image_symm [T2Space M] (ν : L.Density) (x : M) {A : Set (Fin m → ℂ)}
    (hA : MeasurableSet A) (hAt : A ⊆ (L.chart x).target) :
    ν.measure ((L.chart x).symm '' A) = ∫⁻ z in A, ENNReal.ofReal (Real.exp (ν.log x z)) := by
  have hm : MeasurableSet ((L.chart x).symm '' A) :=
    hA.image_of_continuousOn_injOn ((L.chart x).continuousOn_symm.mono hAt)
      ((L.chart x).symm.injOn.mono hAt)
  have hs : (L.chart x).symm '' A ⊆ (L.chart x).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (L.chart x).map_target (hAt hz)
  have hAA : (L.chart x).symm ⁻¹' ((L.chart x).symm '' A) ∩ (L.chart x).target = A := by
    ext z
    refine ⟨fun ⟨⟨w, hw, hwz⟩, hz⟩ => ?_, fun hz => ⟨⟨z, hz, rfl⟩, hAt hz⟩⟩
    rwa [← (L.chart x).symm.injOn (hAt hw) hz hwz]
  rw [← Measure.restrict_eq_self _ hs, ν.restrict_source x,
    Measure.map_apply_of_aemeasurable (ν.aemeasurable_symm x) hm, withDensity_apply',
    Measure.restrict_restrict' (L.chart x).open_target.measurableSet, hAA]

/-- **A smooth measure in two charts.** -/
theorem Density.exp_log_eq [T2Space M] (ν : L.Density) {x y : M} {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    Real.exp (ν.log x z) = ‖(jacobian (L.chart y ∘ (L.chart x).symm) z).det‖ ^ 2 *
      Real.exp (ν.log y (L.chart y ((L.chart x).symm z))) := by
  set T := (L.chart x).symm.trans (L.chart y) with hT
  have hTo := T.open_source
  have hx : T.source ⊆ (L.chart x).target := fun w hw => hw.1
  have hy : Set.MapsTo T T.source (L.chart y).target := fun w hw => (L.chart y).map_source hw.2
  have hd : ∀ w ∈ T.source, DifferentiableAt ℂ T w := fun w hw => differentiableAt_change hw
  have hlx : ContinuousOn (fun w => Real.exp (ν.log x w)) T.source :=
    Real.continuous_exp.comp_continuousOn ((ν.contDiffOn_log x).continuousOn.mono hx)
  have hly : ContinuousOn (fun w => ‖(jacobian T w).det‖ ^ 2 * Real.exp (ν.log y (T w)))
      T.source := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn
      ((ν.contDiffOn_log y).continuousOn.comp T.continuousOn hy))
    simp only [det_jacobian]
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn
      (StableMappingClass.Moduli.differentiableOn_fderiv hTo
        (L.differentiableOn_change x y)).continuousOn).norm.pow 2
  have hae : (fun w => Real.exp (ν.log x w)) =ᵐ[volume.restrict T.source]
      fun w => ‖(jacobian T w).det‖ ^ 2 * Real.exp (ν.log y (T w)) := by
    have key : (fun w => ENNReal.ofReal (Real.exp (ν.log x w))) =ᵐ[volume.restrict T.source]
        fun w => ENNReal.ofReal (‖(jacobian T w).det‖ ^ 2 * Real.exp (ν.log y (T w))) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
        (hlx.aemeasurable hTo.measurableSet).ennreal_ofReal
        (hly.aemeasurable hTo.measurableSet).ennreal_ofReal fun A hA _ => ?_
      rw [Measure.restrict_restrict hA]
      have hA' := hA.inter hTo.measurableSet
      have hTA : MeasurableSet (T '' (A ∩ T.source)) :=
        hA'.image_of_continuousOn_injOn (T.continuousOn.mono Set.inter_subset_right)
          (T.injOn.mono Set.inter_subset_right)
      have h1 : (L.chart x).symm '' (A ∩ T.source) = (L.chart y).symm '' (T '' (A ∩ T.source)) := by
        rw [Set.image_image]
        exact Set.image_congr fun w hw => ((L.chart y).left_inv hw.2.2).symm
      rw [← ν.measure_image_symm x hA' (Set.inter_subset_right.trans hx), h1,
        ν.measure_image_symm y hTA ((Set.image_mono Set.inter_subset_right).trans hy.image_subset),
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA'
          (fun w hw => ((hd w hw.2).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
          (T.injOn.mono Set.inter_subset_right)]
      refine setLIntegral_congr_fun hA' fun w hw => ?_
      rw [abs_det_fderiv_eq (hd w hw.2), ENNReal.ofReal_mul (by positivity)]
    filter_upwards [key] with w hw
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (by positivity)).1 hw
  exact Measure.eqOn_open_of_ae_eq hae hTo hlx hly hz

/-- A smooth measure times a smooth positive function. -/
theorem Density.exists_mul (ν : L.Density) {r : M → ℝ} (hr : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ r)
    (hpos : ∀ p, 0 < r p) : ∃ ν' : L.Density, ν'.measure =
      ν.measure.withDensity (fun p => ENNReal.ofReal (r p)) ∧ ∀ x, ν'.log x = fun z =>
        ν.log x z + Real.log (r ((L.chart x).symm z)) := by
  have hm : Measurable fun p => ENNReal.ofReal (r p) := hr.continuous.measurable.ennreal_ofReal
  refine ⟨{ measure := ν.measure.withDensity (fun p => ENNReal.ofReal (r p))
            log := fun x z => ν.log x z + Real.log (r ((L.chart x).symm z))
            contDiffOn_log := fun x => (ν.contDiffOn_log x).add
              ((hr.comp_contMDiffOn (L.contMDiffOn_symm x)).contDiffOn.log fun z _ => (hpos _).ne')
            restrict_source := fun x => ?_ }, rfl, fun x => rfl⟩
  have ht := (L.chart x).open_target.measurableSet
  rw [restrict_withDensity (L.chart x).open_source.measurableSet, ν.restrict_source x,
    withDensity_map_of_aemeasurable (ν.aemeasurable_symm x) hm, ← withDensity_mul₀]
  · refine congrArg (Measure.map _) (withDensity_congr_ae (ae_of_all _ fun z => ?_))
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add, Real.exp_log (hpos _)]
  · exact ((Real.continuous_exp.comp_continuousOn
      (ν.contDiffOn_log x).continuousOn).aemeasurable ht).ennreal_ofReal
  · exact hm.comp_aemeasurable ((L.chart x).continuousOn_symm.aemeasurable ht)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The determinant of the Kähler metric is positive. -/
theorem det_levi_pos {x : M} {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) :
    0 < (levi (L.weight x) z).det.re :=
  (Complex.pos_iff.1 (L.posDef_levi x z hz).det_pos).1

omit [MeasurableSpace M] [BorelSpace M] in
/-- The determinant of the Kähler metric in two charts. -/
theorem det_levi_eq {x y : M} {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) : (levi (L.weight x) z).det.re =
      ‖(jacobian (L.chart y ∘ (L.chart x).symm) z).det‖ ^ 2 *
        (levi (L.weight y) (L.chart y ((L.chart x).symm z))).det.re := by
  obtain ⟨G, hGd, hG⟩ := L.exists_frame_change x y
  have h : ((jacobian (L.chart y ∘ (L.chart x).symm) z).map conj).det =
      conj (jacobian (L.chart y ∘ (L.chart x).symm) z).det := (RingHom.map_det _ _).symm
  rw [levi_weight_eq hGd hG hz, det_mul, det_mul, det_transpose, h, mul_right_comm,
    Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- **The volume of the Kähler metric times a positive function** is a smooth measure. -/
theorem exists_kahler_density [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (L : PositiveLine n m M P) {Φ : M → ℝ} (hΦ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Φ) :
    ∃ ν : L.Density, ∀ x, ∀ z ∈ (L.chart x).target,
      ν.log x z = Real.log (levi (L.weight x) z).det.re + Φ ((L.chart x).symm z) := by
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners (I := 𝓡 n) (M := M)
  obtain ⟨ν, -⟩ := L.exists_density_eq_volumeMeasure G
  let q : M → M → ℝ := fun x p =>
    (levi (L.weight x) (L.chart x p)).det.re / Real.exp (ν.log x (L.chart x p))
  have hq : ∀ {x p}, p ∈ (L.chart x).source → q x p = q p p := fun {x p} hp => by
    have hz := L.mem_source_change hp (L.mem_source p)
    have h1 := det_levi_eq hz
    have h2 := ν.exp_log_eq hz
    rw [(L.chart x).left_inv hp] at h1 h2
    have hJ := (isUnit_det_jacobian_change hz).ne_zero
    show _ / _ = _ / _
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hJ))]
  have hqpos : ∀ p, 0 < q p p := fun p =>
    div_pos (det_levi_pos ((L.chart p).map_source (L.mem_source p))) (Real.exp_pos _)
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun p => q p p := fun x => by
    have hx := (L.chart x).open_source.mem_nhds (L.mem_source x)
    have hn := (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
    have h1 : ContDiffAt ℝ ∞ (fun z => (levi (L.weight x) z).det.re / Real.exp (ν.log x z))
        (L.chart x x) := by
      refine ContDiffAt.div (Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_det
        fun a c => ?_)) ((ν.contDiffOn_log x).contDiffAt hn).exp (Real.exp_ne_zero _)
      exact contDiffAt_wirtinger (contDiffAt_wirtinger
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((L.contDiffOn_weight x).contDiffAt hn)) _ _)
        _ _
    refine (h1.contMDiffAt.comp x
      ((L.contMDiffOn_chart x).contMDiffAt hx)).congr_of_eventuallyEq ?_
    filter_upwards [hx] with p hp using (hq hp).symm
  obtain ⟨ν', -, hν'⟩ := ν.exists_mul (r := fun p => q p p * Real.exp (Φ p))
    (hsm.mul (Real.contDiff_exp.contMDiff.comp hΦ)) fun p => mul_pos (hqpos p) (Real.exp_pos _)
  refine ⟨ν', fun x z hz => ?_⟩
  have hp := (L.chart x).map_target hz
  have e : q ((L.chart x).symm z) ((L.chart x).symm z) =
      (levi (L.weight x) z).det.re / Real.exp (ν.log x z) := by
    rw [← hq hp]
    show _ / _ = _
    rw [(L.chart x).right_inv hz]
  rw [hν']
  show ν.log x z + Real.log (q _ _ * _) = _
  rw [e, Real.log_mul (div_pos (det_levi_pos hz) (Real.exp_pos _)).ne' (Real.exp_ne_zero _),
    Real.log_div (det_levi_pos hz).ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

end PositiveLine

end FurtherTheory.Faithful
