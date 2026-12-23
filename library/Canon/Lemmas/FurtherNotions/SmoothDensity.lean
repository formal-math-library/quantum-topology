/-
Smooth positive densities in all charts of a smooth manifold.
-/
import Canon.Lemmas.FurtherTheory.BVFields.Density
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth positive densities do not depend on the charts

`BVTheory.IsSmoothPositiveDensity` asks for a smooth positive function in the preferred chart at
every point.  On a smooth manifold there is then one in every chart of the smooth structure, and
diffeomorphisms carry smooth positive densities to such densities.

## Main results

* `FurtherNotions.SmoothDensity.isSmoothPositiveDensity_iff_maximalAtlas`
* `FurtherNotions.SmoothDensity.isSmoothPositiveDensity_map_iff`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set

noncomputable section

namespace FurtherNotions.SmoothDensity

variable {n : ℕ}

/-- The determinant is a smooth function of a linear map. -/
theorem contDiff_det {k : WithTop ℕ∞} :
    ContDiff ℝ k fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A.det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∏ i, EuclideanSpace.proj (𝕜 := ℝ) (σ i) (A (b i)) := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    simp [b, LinearMap.toMatrix_apply]
  rw [h]
  refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).contDiff).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (b i)).contDiff

variable {M : Type*} [TopologicalSpace M]

/-! ### Two charts -/

section Overlap

variable (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))

/-- The overlap of two charts, seen in the first. -/
def overlap : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' f.source

/-- The function that presents, in the chart `e`, the measure that `ρ` presents in the chart
`f`. -/
def transport (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |(fderiv ℝ (f ∘ e.symm) y).det| * ρ (f (e.symm y))

theorem isOpen_overlap : IsOpen (overlap e f) :=
  e.continuousOn_symm.isOpen_inter_preimage e.open_target f.open_source

variable {e f} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The change of coordinates has a nonvanishing determinant. -/
theorem det_fderiv_ne_zero (h : ContDiffOn ℝ ∞ (f ∘ e.symm) (overlap e f))
    (h' : ContDiffOn ℝ ∞ (e ∘ f.symm) (overlap f e)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ overlap e f) : (fderiv ℝ (f ∘ e.symm) y).det ≠ 0 := by
  have hy' : f (e.symm y) ∈ overlap f e :=
    ⟨f.map_source hy.2, by
      rw [mem_preimage, f.left_inv hy.2]
      exact e.map_target hy.1⟩
  have h1 := ((h.contDiffAt ((isOpen_overlap e f).mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have h2 := ((h'.contDiffAt ((isOpen_overlap f e).mem_nhds hy')).differentiableAt
    (by simp)).hasFDerivAt
  have h3 : (e ∘ f.symm) ∘ (f ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_overlap e f).mem_nhds hy] with z hz
    simp [f.left_inv hz.2, e.right_inv hz.1]
  have h4 := congrArg ContinuousLinearMap.det
    ((h2.comp y h1).unique ((hasFDerivAt_id y).congr_of_eventuallyEq h3))
  intro h0
  rw [ContinuousLinearMap.det] at h0
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0,
    mul_zero] at h4
  simp [ContinuousLinearMap.det] at h4

theorem contDiffOn_transport (h : ContDiffOn ℝ ∞ (f ∘ e.symm) (overlap e f))
    (h' : ContDiffOn ℝ ∞ (e ∘ f.symm) (overlap f e)) (hρ : ContDiffOn ℝ ∞ ρ f.target) :
    ContDiffOn ℝ ∞ (transport e f ρ) (overlap e f) :=
  ((contDiff_det.comp_contDiffOn (h.fderiv_of_isOpen (isOpen_overlap e f) (by simp))).abs
    fun _ hy => det_fderiv_ne_zero h h' hy).mul (hρ.comp h fun _ hy => f.map_source hy.2)

theorem transport_pos (h : ContDiffOn ℝ ∞ (f ∘ e.symm) (overlap e f))
    (h' : ContDiffOn ℝ ∞ (e ∘ f.symm) (overlap f e)) (hρ : ∀ y ∈ f.target, 0 < ρ y)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ overlap e f) : 0 < transport e f ρ y :=
  mul_pos (abs_pos.2 (det_fderiv_ne_zero h h' hy)) (hρ _ (f.map_source hy.2))

end Overlap

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### A measure in a chart -/

section Chart

variable (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))

/-- The part of the target of a chart that goes to a measurable set is measurable. -/
theorem measurableSet_target_inter {S : Set M} (hS : MeasurableSet S) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' S) := by
  convert e.open_target.measurableSet.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 e.continuousOn_symm).measurable hS) using 1
  ext y
  simp [and_comm]

theorem aemeasurable_symm (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    AEMeasurable e.symm ((volume.restrict e.target).withDensity ρ) :=
  (e.continuousOn_symm.aemeasurable e.open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The image in `M` of a density on the target of a chart. -/
theorem map_symm_apply (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) {S : Set M} (hS : MeasurableSet S) :
    Measure.map e.symm ((volume.restrict e.target).withDensity ρ) S =
      ∫⁻ y in e.target ∩ e.symm ⁻¹' S, ρ y := by
  have hT := e.open_target.measurableSet
  have h : (e.symm ⁻¹' S : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[(volume.restrict
      e.target).withDensity ρ] (e.target ∩ e.symm ⁻¹' S : Set (EuclideanSpace ℝ (Fin n))) :=
    Filter.eventuallyEq_set.2 ((ae_restrict_mem hT).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun y hy =>
        ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩)
  have hm := measurableSet_target_inter e hS
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_symm e ρ) hS, measure_congr h,
    withDensity_apply _ hm, Measure.restrict_restrict hm, inter_assoc, inter_comm _ e.target,
    ← inter_assoc, inter_self]

variable {e} {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- `μ` is presented in the chart `e` by a smooth positive function `ρ`. -/
def IsDensityIn (μ : Measure M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
    μ.restrict e.source =
      Measure.map e.symm ((volume.restrict e.target).withDensity fun y => ENNReal.ofReal (ρ y))

/-- **Change of coordinates**: in another chart the measure of the sets inside the overlap is given
by the transported function. -/
theorem IsDensityIn.measure_eq (hρ : IsDensityIn μ f ρ)
    (h : ContDiffOn ℝ ∞ (f ∘ e.symm) (overlap e f)) {S : Set M} (hS : MeasurableSet S)
    (he : S ⊆ e.source) (hf : S ⊆ f.source) :
    μ S = ∫⁻ y in e.target ∩ e.symm ⁻¹' S, ENNReal.ofReal (transport e f ρ y) := by
  have hm := measurableSet_target_inter e hS
  have hsub : e.target ∩ e.symm ⁻¹' S ⊆ overlap e f := fun y hy => ⟨hy.1, hf hy.2⟩
  have himg : (f ∘ e.symm) '' (e.target ∩ e.symm ⁻¹' S) = f.target ∩ f.symm ⁻¹' S := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨f.map_source (hf hy.2), by simpa [f.left_inv (hf hy.2)] using hy.2⟩
    · refine ⟨e (f.symm z), ⟨e.map_source (he hz.2), ?_⟩, ?_⟩
      · simpa [e.left_inv (he hz.2)] using hz.2
      · simp [e.left_inv (he hz.2), f.right_inv hz.1]
  have hinj : InjOn (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) := fun a ha b hb hab => by
    rw [← e.right_inv ha.1, ← e.right_inv hb.1]
    exact congrArg e (f.injOn (hf ha.2) (hf hb.2) hab)
  rw [← Measure.restrict_eq_self μ hf, hρ.2.2, map_symm_apply f _ hS, ← himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
      (fun y hy => (((h.contDiffAt ((isOpen_overlap e f).mem_nhds (hsub hy))).differentiableAt
        (by simp)).hasFDerivAt).hasFDerivWithinAt) hinj]
  exact setLIntegral_congr_fun hm fun y _ => (ENNReal.ofReal_mul (abs_nonneg _)).symm

end Chart

/-! ### All charts of a manifold -/

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

theorem isSmoothPositiveDensity_iff_chartAt :
    BVTheory.IsSmoothPositiveDensity n μ ↔
      ∀ x : M, ∃ ρ, IsDensityIn μ (chartAt (EuclideanSpace ℝ (Fin n)) x) ρ := by
  simp [BVTheory.IsSmoothPositiveDensity, IsDensityIn]

variable [IsManifold (𝓡 n) ∞ M]

/-- A smooth positive density is presented by a function in every chart of the smooth
structure. -/
theorem exists_isDensityIn (hμ : BVTheory.IsSmoothPositiveDensity n μ)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) : ∃ ρ, IsDensityIn μ e ρ := by
  choose r hr using isSmoothPositiveDensity_iff_chartAt.1 hμ
  let c := fun x : M => chartAt (EuclideanSpace ℝ (Fin n)) x
  have hcm : ∀ x, c x ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  have hc : ∀ f ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∀ g ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M,
      ContDiffOn ℝ ∞ (g ∘ f.symm) (overlap f g) := fun f hf g hg => by
    simpa [overlap] using contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid
      (IsManifold.compatible_of_mem_maximalAtlas hf hg))
  have hsmooth : ∀ x, ContDiffOn ℝ ∞ (transport e (c x) (r x)) (overlap e (c x)) := fun x =>
    contDiffOn_transport (hc _ he _ (hcm x)) (hc _ (hcm x) _ he) (hr x).1
  have hpos : ∀ x, ∀ y ∈ overlap e (c x), 0 < transport e (c x) (r x) y := fun x _ hy =>
    transport_pos (hc _ he _ (hcm x)) (hc _ (hcm x) _ he) (hr x).2.1 hy
  have hagree : ∀ x x', ∀ y ∈ overlap e (c x), y ∈ overlap e (c x') →
      transport e (c x) (r x) y = transport e (c x') (r x') y := by
    intro x x' y hy hy'
    refine FurtherTheory.BV.eq_of_forall_setLIntegral_eq
      ((isOpen_overlap e (c x)).inter (isOpen_overlap e (c x')))
      ((hsmooth x).continuousOn.mono inter_subset_left)
      ((hsmooth x').continuousOn.mono inter_subset_right) (fun z hz => (hpos x z hz.1).le)
      (fun z hz => (hpos x' z hz.2).le) (fun V hV hVU => ?_) ⟨hy, hy'⟩
    have hVe : V ⊆ e.target := fun z hz => (hVU hz).1.1
    have hS : IsOpen (e.symm '' V) := e.symm.isOpen_image_of_subset_source hV hVe
    have hSe : e.symm '' V ⊆ e.source := image_subset_iff.2 fun z hz => e.map_target (hVe hz)
    have hpre : e.target ∩ e.symm ⁻¹' (e.symm '' V) = V := by
      refine Subset.antisymm ?_ fun z hz => ⟨hVe hz, z, hz, rfl⟩
      rintro z ⟨hz, w, hw, hwz⟩
      rwa [← e.right_inv hz, ← hwz, e.right_inv (hVe hw)]
    have h := (hr x).measure_eq (hc _ he _ (hcm x)) hS.measurableSet hSe
      (image_subset_iff.2 fun z hz => (hVU hz).1.2)
    have h' := (hr x').measure_eq (hc _ he _ (hcm x')) hS.measurableSet hSe
      (image_subset_iff.2 fun z hz => (hVU hz).2.2)
    rw [hpre] at h h'
    exact h.symm.trans h'
  have hself : ∀ y ∈ e.target, y ∈ overlap e (c (e.symm y)) := fun y hy =>
    ⟨hy, mem_chart_source _ _⟩
  refine ⟨fun y => transport e (c (e.symm y)) (r (e.symm y)) y, fun y hy => ?_,
    fun y hy => hpos _ y (hself y hy), ?_⟩
  · have hnhds := (isOpen_overlap e (c (e.symm y))).mem_nhds (hself y hy)
    refine (((hsmooth (e.symm y)).contDiffAt hnhds).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnhds] with z hz
    exact hagree _ _ z (hself z hz.1) hz
  · obtain ⟨T, -, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := e.target)
      (f := fun y => overlap e (c (e.symm y))) fun y hy =>
        mem_nhdsWithin_of_mem_nhds ((isOpen_overlap e _).mem_nhds (hself y hy))
    have hcov : e.source = ⋃ y ∈ T, e.source ∩ (c (e.symm y)).source := by
      refine Subset.antisymm (fun p hp => ?_) (iUnion₂_subset fun y _ => inter_subset_left)
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hcover (e.map_source hp))
      exact mem_iUnion₂.2 ⟨y, hy, hp, by simpa [e.left_inv hp] using hpy.2⟩
    set ν := Measure.map e.symm ((volume.restrict e.target).withDensity fun y =>
      ENNReal.ofReal (transport e (c (e.symm y)) (r (e.symm y)) y)) with hν
    have hres : μ.restrict e.source = ν.restrict e.source := by
      rw [hcov, Measure.restrict_biUnion_congr hT]
      intro y _
      refine Measure.ext fun S hS => ?_
      have hU : MeasurableSet (S ∩ (e.source ∩ (c (e.symm y)).source)) :=
        hS.inter (e.open_source.inter (c _).open_source).measurableSet
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, hν, map_symm_apply e _ hU,
        (hr (e.symm y)).measure_eq (hc _ he _ (hcm (e.symm y))) hU (fun p hp => hp.2.1)
          fun p hp => hp.2.2]
      exact setLIntegral_congr_fun (measurableSet_target_inter e hU) fun z hz =>
        congrArg ENNReal.ofReal (hagree _ _ z ⟨hz.1, hz.2.2.2⟩ (hself z hz.1))
    rw [hres]
    refine Measure.ext fun S hS => ?_
    rw [Measure.restrict_apply hS, hν, map_symm_apply e _ (hS.inter e.open_source.measurableSet),
      map_symm_apply e _ hS]
    congr 2
    ext z
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, e.map_target h.1⟩⟩

/-- **Smooth positive densities do not depend on the charts**: the preferred charts may be replaced
by all charts of the smooth structure. -/
theorem isSmoothPositiveDensity_iff_maximalAtlas :
    BVTheory.IsSmoothPositiveDensity n μ ↔
      ∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ ρ, IsDensityIn μ e ρ :=
  ⟨fun h _ he => exists_isDensityIn h he, fun h => isSmoothPositiveDensity_iff_chartAt.2 fun x =>
    h _ (IsManifold.chart_mem_maximalAtlas x)⟩

variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

theorem isSmoothPositiveDensity_map (Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (h : BVTheory.IsSmoothPositiveDensity n μ) :
    BVTheory.IsSmoothPositiveDensity n (μ.map Φ) := by
  refine isSmoothPositiveDensity_iff_chartAt.2 fun x => ?_
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x with hφ
  set e := Φ.toHomeomorph.toOpenPartialHomeomorph.trans φ with he
  have hΦ : Measurable Φ := Φ.continuous.measurable
  obtain ⟨ρ, h1, h2, h3⟩ := exists_isDensityIn h (e := e)
    (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((contMDiffOn_chart (x := x)).comp Φ.contMDiff.contMDiffOn fun y hy => by simpa [he] using hy)
      (Φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_chart_symm (x := x)).mono (by simp [he, hφ]))))
  have ht : e.target = φ.target := by simp [he]
  have hs : e.source = Φ ⁻¹' φ.source := by simp [he]
  refine ⟨ρ, ht ▸ h1, ht ▸ h2, ?_⟩
  rw [Measure.restrict_map hΦ φ.open_source.measurableSet, ← hs, h3,
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_symm e _), ht]
  congr 1
  funext y
  simp [he]

/-- **Diffeomorphisms carry smooth positive densities to smooth positive densities**, and no other
measures. -/
theorem isSmoothPositiveDensity_map_iff (Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    BVTheory.IsSmoothPositiveDensity n (μ.map Φ) ↔ BVTheory.IsSmoothPositiveDensity n μ := by
  refine ⟨fun h => ?_, isSmoothPositiveDensity_map Φ⟩
  have h' := isSmoothPositiveDensity_map Φ.symm h
  rwa [Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable,
    show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, Measure.map_id] at h'

end FurtherNotions.SmoothDensity
