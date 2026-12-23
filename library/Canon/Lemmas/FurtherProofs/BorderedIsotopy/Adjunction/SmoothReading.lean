/-
Tangent fields of a Riemann surface in a smooth chart.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Immersion
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.FloerAnalysis.IND.Field

/-!
# Fields in smooth charts

A continuous tangent field of a Riemann surface has continuous readings in smooth charts, and a
constant reading, cut off inside the chart, is a continuous field.  The reading of the velocity of
a curve is the derivative of the curve in the chart, and a smooth chart multiplies the areas of
pairs of tangent vectors by its determinant.

## Main definitions

* `BorderedFloer.Isotopy.reading`: the reading of tangent vectors.
* `BorderedFloer.Isotopy.constantReading`: the tangent vectors with a given reading.

## Main results

* `BorderedFloer.Isotopy.im_conj_mul_apply`: the area of two images.
* `BorderedFloer.Isotopy.hasDerivAt_reading_velocity`: the velocity of a curve.
* `BorderedFloer.Isotopy.continuousOn_reading`: the reading of a field.
* `BorderedFloer.Isotopy.isContinuousField_constantReading`: fields with constant readings.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Isotopy

/-- A linear map of the plane multiplies areas by its determinant. -/
theorem im_conj_mul_apply (L : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    (conj (L v) * L w).im = CPT.planeDet L * (conj v * w).im := by
  rw [CPT.apply_eq_re_im L v, CPT.apply_eq_re_im L w, CPT.planeDet]
  simp [Complex.mul_im, Complex.mul_re]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Tangent vectors at the point in the smooth chart `c`. -/
def reading (c : OpenPartialHomeomorph S ℂ) (p : S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c p

/-- The tangent vector at the point with a given reading. -/
def constantReading (c : OpenPartialHomeomorph S ℂ) (a : ℂ) (p : S) : ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c p) a

variable {c : OpenPartialHomeomorph S ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
include hc

/-- The reading is the derivative in the chart at the point. -/
theorem hasFDerivAt_reading {p : S} (hp : p ∈ c.source) :
    HasFDerivAt (c ∘ (chartAt ℂ p).symm) (reading c p) (chartAt ℂ p p) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (c ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    have := (mdifferentiableAt_iff _ _).1 hmd |>.2
    simpa [writtenInExtChartAt, Function.comp_def, differentiableWithinAt_univ, chartAt_self_eq]
      using this
  rw [reading, hmd.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps]
  rw [fderivWithin_univ]
  exact hd.hasFDerivAt

/-- **The velocity of a curve** is read as the derivative of the curve in the chart. -/
theorem hasDerivAt_reading_velocity {γ : Circle → S} {s : Circle}
    (hγ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ s) (hs : γ s ∈ c.source) :
    HasDerivAt (fun θ : ℝ => c (γ (s * Circle.exp θ))) (reading c (γ s) (velocity γ s)) 0 := by
  have h1 := Gluing.hasDerivAt_velocity hγ
  have h0 : γ (s * Circle.exp 0) = γ s := by rw [Circle.exp_zero, mul_one]
  have h2 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by
    show HasFDerivAt (c ∘ (chartAt ℂ (γ s)).symm) _ (chartAt ℂ (γ s) (γ (s * Circle.exp 0)))
    rw [h0]
    exact hasFDerivAt_reading hc hs) h1
  refine h2.congr_of_eventuallyEq ?_
  have hct : ContinuousAt (fun θ : ℝ => γ (s * Circle.exp θ)) 0 :=
    ContinuousAt.comp (g := γ) (by rw [Circle.exp_zero, mul_one]; exact hγ.continuousAt)
      (by fun_prop)
  filter_upwards [hct.preimage_mem_nhds ((chartAt ℂ (γ s)).open_source.mem_nhds
    (by rw [h0]; exact mem_chart_source ℂ _))] with θ hθ
  simp only [Function.comp_apply]
  rw [(chartAt ℂ (γ s)).left_inv hθ]

/-- The vector with a reading. -/
theorem reading_constantReading (a : ℂ) {p : S} (hp : p ∈ c.source) :
    reading c p (constantReading c a p) = a := by
  have h := mfderiv_apply_mfderiv_symm hc (c.map_source hp) a
  rwa [c.left_inv hp] at h

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The change from a holomorphic chart is smooth. -/
theorem contDiffOn_reading (q : S) : ContDiffOn ℝ ∞ (c ∘ (chartAt ℂ q).symm)
    ((chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' c.source) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hc).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).mono
      inter_subset_left) fun _ h => h.2)

variable [RiemannSurface S]

/-- In the chart at a nearby point the reading of a field is that of its component. -/
theorem reading_eq_component (V : S → ℂ) {p q : S} (hp : p ∈ c.source)
    (hpq : p ∈ (chartAt ℂ q).source) :
    reading c p (V p) =
      fderiv ℝ (c ∘ (chartAt ℂ q).symm) (chartAt ℂ q p) (component V (chartAt ℂ q) p) := by
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have h1 : HasFDerivAt (c ∘ (chartAt ℂ q).symm)
      (fderiv ℝ (c ∘ (chartAt ℂ q).symm) (chartAt ℂ q p)) (chartAt ℂ q p) := by
    refine (((contDiffOn_reading hc q).contDiffAt ?_).differentiableAt (by simp)).hasFDerivAt
    exact ((chartAt ℂ q).isOpen_inter_preimage_symm c.open_source).mem_nhds
      ⟨(chartAt ℂ q).map_source hpq, by
        rwa [mem_preimage, (chartAt ℂ q).left_inv hpq]⟩
  have h2 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hq
    (mem_chart_source ℂ p) hpq).hasDerivAt.complexToReal_fderiv
  have hpp : (chartAt ℂ q ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = chartAt ℂ q p := by
    rw [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have h3 := HasFDerivAt.comp (chartAt ℂ p p) (hpp.symm ▸ h1) h2
  have h4 : c ∘ (chartAt ℂ p).symm =ᶠ[𝓝 (chartAt ℂ p p)]
      (c ∘ (chartAt ℂ q).symm) ∘ chartAt ℂ q ∘ (chartAt ℂ p).symm := by
    filter_upwards [((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds
        (by rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]))] with z hz
    simp only [Function.comp_apply]
    rw [(chartAt ℂ q).left_inv hz]
  have h5 := (hasFDerivAt_reading hc hp).unique (h3.congr_of_eventuallyEq h4)
  rw [hpp] at h5
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (V p)) h5

/-- **The reading of a continuous field** is continuous. -/
theorem continuousOn_reading {V : S → ℂ} (hV : IsContinuousField V) :
    ContinuousOn (fun p => reading c p (V p)) c.source := fun q hq => by
  have hs := (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)
  have hO := (chartAt ℂ q).isOpen_inter_preimage_symm c.open_source
  have hm : chartAt ℂ q q ∈ (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' c.source :=
    ⟨mem_chart_target ℂ q, by
      rwa [mem_preimage, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]⟩
  have h1 : ContinuousAt (fun p => fderiv ℝ (c ∘ (chartAt ℂ q).symm) (chartAt ℂ q p)
      (component V (chartAt ℂ q) p)) q :=
    ((((contDiffOn_reading hc q).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hm)).comp ((chartAt ℂ q).continuousAt (mem_chart_source ℂ q))).clm_apply
        ((hV _ (IsManifold.chart_mem_maximalAtlas q)).continuousAt hs)
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [hs, c.open_source.mem_nhds hq] with p hp hpc
  exact (reading_eq_component hc V hpc hp).symm

/-- **A field with constant reading**, cut off inside the chart, is continuous. -/
theorem isContinuousField_constantReading {χ : S → ℝ} (hχ : Continuous χ)
    (hs : tsupport χ ⊆ c.source) (a : ℂ) :
    IsContinuousField fun p => (χ p : ℂ) * constantReading c a p := by
  set V : S → ℂ := fun p => (χ p : ℂ) * constantReading c a p with hV
  intro φ hφ q hq
  have hqa := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have hW := ((chartAt ℂ q).open_source.inter φ.open_source).mem_nhds ⟨mem_chart_source ℂ q, hq⟩
  suffices h : ContinuousAt (component V (chartAt ℂ q)) q by
    refine ((((ChartChange.continuousOn_deriv hqa hφ).continuousAt hW).mul h).congr
      ?_).continuousWithinAt
    filter_upwards [hW] with p hp
    exact (component_change hqa hφ V hp.1 hp.2).symm
  by_cases hqc : q ∈ c.source
  · have hO := fun q' => c.isOpen_inter_preimage_symm (chartAt ℂ (q' : S)).open_source
    have hsm : ∀ q' : S, ContDiffOn ℝ ∞ (chartAt ℂ q' ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' (chartAt ℂ q').source) := fun q' =>
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas q')).comp ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono
          inter_subset_left) fun _ h => h.2)
    have hmem : ∀ {p q'}, p ∈ c.source → p ∈ (chartAt ℂ (q' : S)).source →
        c p ∈ c.target ∩ c.symm ⁻¹' (chartAt ℂ q').source := fun h h' =>
      ⟨c.map_source h, by rwa [mem_preimage, c.left_inv h]⟩
    have h1 : ContinuousAt (fun p => (χ p : ℂ) * fderiv ℝ (chartAt ℂ q ∘ c.symm) (c p) a) q :=
      (Complex.continuous_ofReal.comp hχ).continuousAt.mul
        (((((hsm q).continuousOn_fderiv_of_isOpen (hO q) (by simp)).continuousAt
          ((hO q).mem_nhds (hmem hqc (mem_chart_source ℂ q)))).comp
            (c.continuousAt hqc)).clm_apply continuousAt_const)
    refine h1.congr ?_
    filter_upwards [c.open_source.mem_nhds hqc, (chartAt ℂ q).open_source.mem_nhds
      (mem_chart_source ℂ q)] with p hpc hpq
    have h2 : constantReading c a p = fderiv ℝ (chartAt ℂ p ∘ c.symm) (c p) a := by
      have := Strips.Adjunction.mfderiv_eq_fderiv_chart (U := c.symm) (z := c p)
        ((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hpc)) |>.mdifferentiableAt (by simp)) a
      rwa [c.left_inv hpc] at this
    have h3 := (((hsm p).contDiffAt ((hO p).mem_nhds (hmem hpc
      (mem_chart_source ℂ p)))).differentiableAt (by simp)).hasFDerivAt
    have hpp : (chartAt ℂ p ∘ c.symm) (c p) = chartAt ℂ p p := by
      rw [Function.comp_apply, c.left_inv hpc]
    have h4 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hqa
      (mem_chart_source ℂ p) hpq).hasDerivAt.complexToReal_fderiv
    have h5 : chartAt ℂ q ∘ c.symm =ᶠ[𝓝 (c p)]
        (chartAt ℂ q ∘ (chartAt ℂ p).symm) ∘ chartAt ℂ p ∘ c.symm := by
      filter_upwards [(c.continuousAt_symm (c.map_source hpc)).preimage_mem_nhds
        ((chartAt ℂ p).open_source.mem_nhds
          (by rw [c.left_inv hpc]; exact mem_chart_source ℂ p))] with z hz
      simp only [Function.comp_apply]
      rw [(chartAt ℂ p).left_inv hz]
    have h6 := (HasFDerivAt.comp (c p) (hpp.symm ▸ h4) h3).congr_of_eventuallyEq h5
    rw [h6.fderiv, component, hV]
    simp only [h2, hpp]
    exact mul_left_comm _ _ _
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℂ))) ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hqc (hs h)] with p hp
    have hp0 : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [component, hV, hp0]

end BorderedFloer.Isotopy
