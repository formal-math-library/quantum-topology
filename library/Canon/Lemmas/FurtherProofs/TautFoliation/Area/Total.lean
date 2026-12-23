/-
Stokes' theorem on a compact surface for functions that are locally constant off two families.
-/
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Integral.ChartChange
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Stokes

/-!
# The area of a function, by a partition of unity

## Main results

* `FurtherProofs.TautFoliation.chartArea_congr_chart`: the integral of a two-form does not depend
  on the chart.
* `FurtherProofs.TautFoliation.sum_chartArea_extDeriv`: the integrals of the pieces `f d(ρ η)` add
  up to those of `ρ f dη`.
-/

open MeasureTheory Set Filter Topology Metric Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The changes of coordinates of a Riemann surface keep the orientation. -/
theorem det_tangentCoordChange_pos {c x : S} (hx : x ∈ (chartAt ℂ c).source) :
    0 < (tangentCoordChange 𝓘(ℝ, ℂ) c x x : ℂ →L[ℝ] ℂ).det := by
  have h := im_conj_map_mul_map (tangentCoordChange 𝓘(ℝ, ℂ) c x x) 1
  have h1 : tangentCoordChange 𝓘(ℝ, ℂ) c x x (Complex.I * 1) =
      Complex.I * tangentCoordChange 𝓘(ℝ, ℂ) c x x 1 := by
    rw [tangentCoordChange_real hx (mem_chart_source ℂ x),
      tangentCoordChange_real hx (mem_chart_source ℂ x), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [h1, norm_one, one_pow, mul_one, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.I_mul_im, Complex.ofReal_re] at h
  refine h ▸ Complex.normSq_pos.2 fun h0 => one_ne_zero (α := ℂ) ?_
  have h2 := tangentCoordChange_comp (I := 𝓘(ℝ, ℂ)) (w := c) (x := x) (y := c) (z := x) (v := 1)
    ⟨⟨by rwa [extChartAt_source], mem_extChartAt_source _⟩, by rwa [extChartAt_source]⟩
  rw [h0, map_zero, tangentCoordChange_self (by rwa [extChartAt_source])] at h2
  exact h2.symm

/-- The coefficient of a two-form in a chart. -/
theorem formInChartB_apply_pair (c : S) {x : S} (hx : x ∈ (chartAt ℂ c).source) :
    formInChartB 𝓘(ℝ, ℂ) c κ (chartAt ℂ c x) ![1, Complex.I] =
      (tangentCoordChange 𝓘(ℝ, ℂ) c x x : ℂ →L[ℝ] ℂ).det * κ x ![(1 : ℂ), Complex.I] := by
  have h : (extChartAt 𝓘(ℝ, ℂ) c).symm (chartAt ℂ c x) = x := by
    simpa only [mfld_simps] using (chartAt ℂ c).left_inv hx
  unfold formInChartB
  rw [h]
  refine Eq.trans (congrArg (κ x) (funext fun i => ?_))
    (apply_map_eq_det_mul (κ x) (tangentCoordChange 𝓘(ℝ, ℂ) c x x))
  fin_cases i <;> rfl

/-- The integral in a chart is that of the density of the two-form. -/
theorem chartArea_eq_chartIntegral (c : S) (w : S → ℝ) :
    chartArea c w κ =
      chartIntegral 𝓘(ℝ, ℂ) volume (fun x => κ x ![(1 : ℂ), Complex.I]) c w := by
  unfold chartArea chartIntegral
  have ht : (extChartAt 𝓘(ℝ, ℂ) c).target = (chartAt ℂ c).target := by simp only [mfld_simps]
  rw [ht]
  refine setIntegral_congr_fun (chartAt ℂ c).open_target.measurableSet fun z hz => ?_
  have hs : (extChartAt 𝓘(ℝ, ℂ) c).symm z = (chartAt ℂ c).symm z := by simp only [mfld_simps]
  have hx := (chartAt ℂ c).map_target hz
  have h1 := formInChartB_apply_pair (κ := κ) c hx
  rw [(chartAt ℂ c).right_inv hz] at h1
  simp only [hs, chartJac, abs_of_pos (det_tangentCoordChange_pos hx), h1, smul_eq_mul,
    mul_assoc]
  rfl

/-- **Change of chart**: a two-form that vanishes off the domain of the chart at `c` has the same
integral in both charts, for weights that vanish off the domain of the chart at `c'`. -/
theorem chartArea_congr_chart {c c' : S} {w : S → ℝ} (hκ : ∀ x ∉ (chartAt ℂ c).source, κ x = 0)
    (hw : ∀ x ∉ (chartAt ℂ c').source, w x = 0) : chartArea c w κ = chartArea c' w κ := by
  have h : ∀ c'' : S, chartArea c'' w κ =
      chartArea c'' ((chartAt ℂ c).source.indicator w) κ := fun c'' => by
    unfold chartArea
    refine setIntegral_congr_fun (chartAt ℂ c'').open_target.measurableSet fun z hz => ?_
    by_cases hx : (chartAt ℂ c'').symm z ∈ (chartAt ℂ c).source
    · simp only [indicator_of_mem hx]
    · have h1 := formInChartB_apply_pair (κ := κ) c'' ((chartAt ℂ c'').map_target hz)
      rw [(chartAt ℂ c'').right_inv hz, hκ _ hx] at h1
      simp only [h1]
      simp
  rw [h c, h c', chartArea_eq_chartIntegral, chartArea_eq_chartIntegral]
  refine chartIntegral_congr_chart 𝓘(ℝ, ℂ) volume _ c c' _ fun x hx => ?_
  have hxc : x ∈ (chartAt ℂ c).source := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  have hxc' : x ∈ (chartAt ℂ c').source := by
    by_contra h
    exact hx ((indicator_of_mem hxc _).trans (hw x h))
  simpa only [mfld_simps] using ⟨hxc, hxc'⟩

/-- A smooth two-form with compact support in a chart, weighted by a continuous function and by a
bounded function that is locally constant off a null set, is integrable in the chart. -/
theorem integrableOn_chart {N : Set S} (hN : IsClosed N) (hnull : IsChartNull N) {f : S → ℤ}
    (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ} (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C) {c : S}
    {h : S → ℝ} (hh : Continuous h) (hκ : IsSmoothForm 𝓘(ℝ, ℂ) κ) {K : Set S} (hK : IsCompact K)
    (hKc : K ⊆ (chartAt ℂ c).source) (h0 : ∀ x ∉ K, h x = 0 ∨ κ x = 0) :
    IntegrableOn (fun z => h ((chartAt ℂ c).symm z) * f ((chartAt ℂ c).symm z) *
      formInChartB 𝓘(ℝ, ℂ) c κ z ![1, Complex.I]) (chartAt ℂ c).target := by
  set φ := chartAt ℂ c with hφ
  set G : ℂ → ℝ := fun z => h (φ.symm z) * formInChartB 𝓘(ℝ, ℂ) c κ z ![1, Complex.I] with hG
  have hGc : ContinuousOn G φ.target := by
    refine (hh.comp_continuousOn φ.continuousOn_symm).mul ?_
    have h1 : ContinuousOn (formInChartB 𝓘(ℝ, ℂ) c κ) φ.target := by
      have := (hκ c).continuousOn
      simpa only [mfld_simps] using this
    exact (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, Complex.I]).continuous.comp_continuousOn h1
  have hG0 : ∀ z ∈ φ.target \ φ '' K, G z = 0 := by
    intro z hz
    have hx : φ.symm z ∉ K := fun hx => hz.2 ⟨_, hx, φ.right_inv hz.1⟩
    have h1 := formInChartB_apply_pair (κ := κ) c (φ.map_target hz.1)
    rw [φ.right_inv hz.1] at h1
    rcases h0 _ hx with h2 | h2
    · simp only [hG, h2, zero_mul]
    · rw [h2] at h1
      simp only [hG, h1]
      simp
  have hKt : φ '' K ⊆ φ.target := image_subset_iff.2 fun x hx => φ.map_source (hKc hx)
  have hGi : IntegrableOn G φ.target :=
    ((hGc.mono hKt).integrableOn_compact
      (hK.image_of_continuousOn (φ.continuousOn.mono hKc))).of_forall_sdiff_eq_zero
      φ.open_target.measurableSet hG0
  set V := φ.target ∩ φ.symm ⁻¹' Nᶜ with hV
  have hVo : IsOpen V := φ.isOpen_inter_preimage_symm hN.isOpen_compl
  have hVt : volume (φ.target \ V) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (hnull c)
    have hx : φ.symm z ∈ N := by
      by_contra h
      exact hz.2 ⟨hz.1, h⟩
    exact ⟨φ.symm z, ⟨hx, φ.map_target hz.1⟩, φ.right_inv hz.1⟩
  have hFc : ContinuousOn (fun z => (f (φ.symm z) : ℝ)) V := fun z hz => by
    have h1 := (φ.continuousAt_symm hz.1).eventually (hf _ hz.2)
    exact (continuousAt_const.congr (f := fun _ => (f (φ.symm z) : ℝ))
      (h1.mono fun w hw => by rw [hw])).continuousWithinAt
  have hae : φ.target =ᵐ[volume] V :=
    (ae_eq_set.2 ⟨hVt, by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]⟩)
  have hFm : AEStronglyMeasurable (fun z => (f (φ.symm z) : ℝ)) (volume.restrict φ.target) := by
    rw [Measure.restrict_congr_set hae]
    exact hFc.aestronglyMeasurable hVo.measurableSet
  have hFb : ∀ᵐ z ∂volume.restrict φ.target, ‖(f (φ.symm z) : ℝ)‖ ≤ C := by
    rw [Measure.restrict_congr_set hae]
    exact (ae_restrict_mem hVo.measurableSet).mono fun z hz => hC _ hz.2
  refine (hGi.bdd_mul (c := C) hFm hFb).congr (Eventually.of_forall fun z => ?_)
  simp only [hG]
  ring

/-- The exterior derivative of a form that vanishes off a closed set vanishes off this set. -/
theorem extDeriv_eq_zero_of_notMem {K : Set S} (hK : IsClosed K)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (h0 : ∀ x ∉ K, η x = 0) {x : S}
    (hx : x ∉ K) : extDeriv 𝓘(ℝ, ℂ) η x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, η y = ((0 : ℝ) • η) y := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    rw [h0 y hy, zero_smul]
    rfl
  rw [extDeriv_congr_of_eventuallyEq h1, Manifold.extDeriv_smul, zero_smul]
  rfl

/-- The integrals of `f d(ρ η)` over the functions `ρ` of a partition of unity add up to those of
`ρ f dη`. -/
theorem sum_chartArea_extDeriv [CompactSpace S] {N : Set S} (hN : IsClosed N)
    (hnull : IsChartNull N) {f : S → ℤ} (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ}
    (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C) {ι : Type*} [Fintype ι] {c : ι → S} {ρ : ι → S → ℝ}
    (hρ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ i)) (hsum : ∀ x, ∑ i, ρ i x = 1)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (chartAt ℂ (c i)).source)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    ∑ i, chartArea (c i) (fun x => f x) (extDeriv 𝓘(ℝ, ℂ) fun x => ρ i x • η x) =
      ∑ i, chartArea (c i) (fun x => ρ i x * f x) (extDeriv 𝓘(ℝ, ℂ) η) := by
  set κ : ι → (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ :=
    fun i => extDeriv 𝓘(ℝ, ℂ) fun x => ρ i x • η x with hκdef
  have hsm : ∀ i, IsSmoothForm 𝓘(ℝ, ℂ) fun x => ρ i x • η x := fun i => hη.fun_smul (hρ i)
  have hκ : ∀ i, IsSmoothForm 𝓘(ℝ, ℂ) (κ i) := fun i => (hsm i).extDeriv
  have hκ0 : ∀ i, ∀ x ∉ tsupport (ρ i), κ i x = 0 := fun i x hx =>
    extDeriv_eq_zero_of_notMem (isClosed_tsupport (ρ i)) (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]) hx
  have hκsum : ∀ x, ∑ i, κ i x = extDeriv 𝓘(ℝ, ℂ) η x := by
    intro x
    have h1 := CechDeRham.extDeriv_sum Finset.univ (fun i _ => hsm i)
    have h2 : (∑ i, fun x => ρ i x • η x) = η := by
      funext y
      rw [Finset.sum_apply, ← Finset.sum_smul, hsum, one_smul]
    rw [h2] at h1
    rw [h1, Finset.sum_apply]
  have h1 : ∀ i, chartArea (c i) (fun x => f x) (κ i) =
      ∑ j, chartArea (c i) (fun x => ρ j x * f x) (κ i) := by
    intro i
    unfold chartArea
    rw [← integral_finsetSum _ fun j _ => integrableOn_chart hN hnull hf hC (hρ j).continuous (hκ i)
      (isClosed_tsupport (ρ i)).isCompact (hsub i) fun x hx => Or.inr (hκ0 i x hx)]
    refine setIntegral_congr_fun (chartAt ℂ (c i)).open_target.measurableSet fun z _ => ?_
    simp only [← Finset.sum_mul, hsum, one_mul]
  have h2 : ∀ i j, chartArea (c i) (fun x => ρ j x * f x) (κ i) =
      chartArea (c j) (fun x => ρ j x * f x) (κ i) := fun i j =>
    chartArea_congr_chart (fun x hx => hκ0 i x fun h => hx (hsub i h)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub j h), zero_mul]
  have h3 : ∀ j, ∑ i, chartArea (c j) (fun x => ρ j x * f x) (κ i) =
      chartArea (c j) (fun x => ρ j x * f x) (extDeriv 𝓘(ℝ, ℂ) η) := by
    intro j
    unfold chartArea
    rw [← integral_finsetSum _ fun i _ => integrableOn_chart hN hnull hf hC (hρ j).continuous (hκ i)
      (isClosed_tsupport (ρ j)).isCompact (hsub j) fun x hx =>
        Or.inl (image_eq_zero_of_notMem_tsupport hx)]
    refine setIntegral_congr_fun (chartAt ℂ (c j)).open_target.measurableSet fun z hz => ?_
    simp only [← Finset.mul_sum]
    congr 1
    have h4 := (chartAt ℂ (c j)).right_inv hz
    have h5 : ∀ κ' : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ, _ :=
      fun κ' => formInChartB_apply_pair (κ := κ') (c j) ((chartAt ℂ (c j)).map_target hz)
    simp only [h4] at h5
    simp only [h5, ← Finset.mul_sum, ← hκsum]
    congr 1
    exact (ContinuousAlternatingMap.sum_apply _ _).symm
  calc ∑ i, chartArea (c i) (fun x => f x) (κ i)
      = ∑ i, ∑ j, chartArea (c j) (fun x => ρ j x * f x) (κ i) :=
        Finset.sum_congr rfl fun i _ => (h1 i).trans (Finset.sum_congr rfl fun j _ => h2 i j)
    _ = ∑ j, ∑ i, chartArea (c j) (fun x => ρ j x * f x) (κ i) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => h3 j

end FurtherProofs.TautFoliation
