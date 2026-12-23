/-
The volume of a Riemannian manifold in coordinates which carry a basis to a gauge.
-/
import Canon.Lemmas.Manifold.FrameVolumeParametrisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The volume in coordinates

Let a map from a vector space to a Riemannian manifold carry a basis of the vector space to the
frame of a gauge.  Where the map is injective, the volume is the measure of the vector space for
which the parallelepiped of the basis has the volume one.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.volume_image_of_subset`: volumes.
* `FurtherProofs.InstantonKnot.MetricFrame.setLIntegral_image`: integrals.
-/

open scoped Manifold ContDiff ENNReal
open Function Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} (T : MetricFrame I M n) {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (b : Basis (Fin n) ℝ V)
  {Φ : V → M} {S : Set V}

/-- The volume of an image in the domain of one chart. -/
theorem volume_image_of_subset (x₀ : M) (hS : MeasurableSet S) (hinj : InjOn Φ S)
    (hsub : Φ '' S ⊆ (chartAt H x₀).source) (hk : ∀ y ∈ S, Φ y ∈ T.source k)
    (hΦ : ∀ y ∈ S, MDifferentiableAt 𝓘(ℝ, V) I Φ y)
    (hd : ∀ y ∈ S, ∀ i, mfderiv 𝓘(ℝ, V) I Φ y (b i) = T.gauge k i (Φ y)) :
    T.volume (Φ '' S) = (μ (parallelepiped b))⁻¹ * μ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₁, hy₁⟩
  · simp
  let B : Basis (Fin n) ℝ E := (T.isLocalFrameOn_gauge k).toBasisAt (hk y₁ hy₁)
  let ψ : V ≃L[ℝ] E := (b.equiv B (Equiv.refl _)).toContinuousLinearEquiv
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have himg : Φ '' S = (Φ ∘ ψ.symm) '' (ψ '' S) := by
    rw [← image_comp]
    simp [comp_def]
  have hm : MeasurableSet (Φ '' S) := hS.image_of_continuousOn_injOn
    (fun y hy => (hΦ y hy).continuousAt.continuousWithinAt) hinj
  have hder (y : V) (hy : y ∈ S) : HasMFDerivAt 𝓘(ℝ, E) I (Φ ∘ ψ.symm) (ψ y)
      ((mfderiv 𝓘(ℝ, V) I Φ y).comp (ψ.symm : E →L[ℝ] V)) := by
    refine HasMFDerivAt.comp (ψ y) (g := Φ) ?_ ψ.symm.hasFDerivAt.hasMFDerivAt
    rw [ψ.symm_apply_apply]
    exact (hΦ y hy).hasMFDerivAt
  have hderiv (y : V) (hy : y ∈ S) (w : V) :
      mfderiv 𝓘(ℝ, E) I (Φ ∘ ψ.symm) (ψ y) (ψ w) = mfderiv 𝓘(ℝ, V) I Φ y w := by
    rw [(hder y hy).mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, V) I Φ y) (ψ.symm_apply_apply w)
  have := ψ.isAddHaarMeasure_map μ
  have h := frameVolume_image_of_mfderiv (f := Φ ∘ ψ.symm) (T.gauge k) (fun i => ψ (b i)) x₀
    (hψ.measurableSet_image.2 hS) (himg ▸ hm) ?_ (himg ▸ hsub) ?_ ?_ ?_
  · have h1 : (parallelepiped fun i => ψ (b i)) = ψ '' parallelepiped b :=
      (image_parallelepiped ψ.toLinearEquiv.toLinearMap b).symm
    rw [himg, ← T.frameVolume_gauge k, h, frameVolume_vectorSpace_const (μ.map ψ), h1,
      Measure.smul_apply, smul_eq_mul, hψ.map_apply, hψ.map_apply, ψ.injective.preimage_image,
      ψ.injective.preimage_image]
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    exact congrArg ψ (hinj hy hz (by simpa using h))
  · rintro _ ⟨y, hy, rfl⟩
    exact (hder y hy).mdifferentiableAt
  · rintro _ ⟨y, hy, rfl⟩
    let A : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) I Φ y
    let B' : Basis (Fin n) ℝ E := (T.isLocalFrameOn_gauge k).toBasisAt (hk y hy)
    have h1 : (A : V →ₗ[ℝ] E) = (b.equiv B' (Equiv.refl _)).toLinearMap :=
      b.ext fun i => (hd y hy i).trans ((b.equiv_apply i B' _).trans
        (IsLocalFrameOn.toBasisAt_coe _ _ i)).symm
    have h2 : Injective A := fun v w h => (b.equiv B' (Equiv.refl _)).injective
      ((LinearMap.congr_fun h1 v).symm.trans (h.trans (LinearMap.congr_fun h1 w)))
    rw [(hder y hy).mfderiv]
    exact h2.comp ψ.symm.injective
  · rintro _ ⟨y, hy, rfl⟩ i
    rw [hderiv y hy, hd y hy]
    exact congrArg (T.gauge k i) (congrArg Φ (ψ.symm_apply_apply y))

/-- **The integral in coordinates.** -/
theorem setLIntegral_image (hS : MeasurableSet S) (hinj : InjOn Φ S)
    (hk : ∀ y ∈ S, Φ y ∈ T.source k) (hΦ : ∀ y ∈ S, MDifferentiableAt 𝓘(ℝ, V) I Φ y)
    (hd : ∀ y ∈ S, ∀ i, mfderiv 𝓘(ℝ, V) I Φ y (b i) = T.gauge k i (Φ y)) (g : M → ℝ≥0∞) :
    ∫⁻ x in Φ '' S, g x ∂T.volume = (μ (parallelepiped b))⁻¹ * ∫⁻ y in S, g (Φ y) ∂μ := by
  have hc : ContinuousOn Φ S := fun y hy => (hΦ y hy).continuousAt.continuousWithinAt
  have he : MeasurableEmbedding (S.domRestrict Φ) := hc.measurableEmbedding hS hinj
  have hv : MeasurableEmbedding ((↑) : S → V) := .subtype_coe hS
  let U (y : S) : Set S := {z | Φ z ∈ (chartAt H (Φ y)).source}
  have hU (y : S) : IsOpen (U y) :=
    (chartAt H (Φ y)).open_source.preimage (continuousOn_iff_continuous_domRestrict.1 hc)
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have := ht.to_subtype
  have h : T.volume.comap (S.domRestrict Φ) =
      (μ (parallelepiped b))⁻¹ • μ.comap ((↑) : S → V) := by
    refine Measure.ext_of_iUnion_eq_univ (s := fun y : t => U y) ?_
      fun y => Measure.ext fun P hP => ?_
    · rw [iUnion_coe_set, htU, eq_univ_iff_forall]
      exact fun y => mem_iUnion.2 ⟨y, mem_chart_source H (Φ y)⟩
    · have h1 : S.domRestrict Φ '' (P ∩ U y) = Φ '' ((↑) '' (P ∩ U y)) := image_comp Φ _ _
      have h2 : ((↑) '' (P ∩ U y) : Set V) ⊆ S := Subtype.coe_image_subset _ _
      rw [Measure.restrict_apply hP, Measure.restrict_apply hP, he.comap_apply, h1,
        Measure.smul_apply, hv.comap_apply, smul_eq_mul]
      refine T.volume_image_of_subset μ b (Φ y) (hv.measurableSet_image.2
        (hP.inter (hU y).measurableSet)) (hinj.mono h2) ?_ (fun z hz => hk z (h2 hz))
        (fun z hz => hΦ z (h2 hz)) fun z hz => hd z (h2 hz)
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact hz.2
  rw [← range_domRestrict, ← he.map_comap, he.lintegral_map, h, lintegral_smul_measure,
    ← lintegral_subtype_comap hS]
  rfl

end FurtherProofs.InstantonKnot.MetricFrame
