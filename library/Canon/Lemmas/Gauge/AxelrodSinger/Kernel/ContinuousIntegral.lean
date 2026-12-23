/-
Integrals of continuous functions times the volume form over one point.
-/
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Operator
import Canon.Lemmas.Manifold.Integral.Partition
import Canon.Lemmas.Manifold.RefinedIntegral

/-!
# Integrals of continuous functions over one point

A form of top degree at one point whose value in every chart is a continuous function times the
Riemannian volume has the integral of that function over the manifold; when the function is the
pointwise inner product of two sections of forms with values in a flat bundle this is the inner
product of the sections.

## Main definitions

* `Gauge.AxelrodSinger.IsVolumeCoefficient g o F f`: the form `F` is `f` times the volume.
* `Gauge.AxelrodSinger.volumeIntegral g o f`: the integral of `f` against the volume.
* `Gauge.AxelrodSinger.flatInner g o u w`: the inner product of two families of tuples at a point.

## Main results

* `Gauge.AxelrodSinger.IsVolumeCoefficient.isIntegralOverConfigurations`;
* `Gauge.AxelrodSinger.volumeIntegral_flatInner`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Manifold DiracSystem.SectionCharts
open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- The signed value of `F` on the frame of every chart is `f` times the Riemannian volume of
that chart. -/
def IsVolumeCoefficient
    (F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ) (f : M → ℝ) : Prop :=
  ∀ c x : M, x ∈ (extChartAt (𝓡 3) c).source →
    configurationSign o (fun _ : Fin 1 => c) (fun _ => x) *
        F (fun _ => x) (configurationChartFrame (fun _ : Fin 1 => c) fun _ => x) =
      f x * |(positiveFrameInChart g o c (extChartAt (𝓡 3) c x)).det|⁻¹

/-- The integral of a function against the Riemannian volume. -/
def volumeIntegral [T2Space M] [CompactSpace M] (f : M → ℝ) : ℝ :=
  ∑ c ∈ chartIndex (𝓡 3) M, chartIntegral (𝓡 3) volume (fun x => volumeDensity g o x * f x) c
    ((chartPartition (𝓡 3) M).1 c)

variable {g o} {F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {f : M → ℝ}

/-- A continuous function times the volume is a continuous density. -/
theorem isContinuousDensity_volumeDensity_mul (hf : Continuous f) :
    IsContinuousDensity (𝓡 3) fun x => volumeDensity g o x * f x := fun c => by
  obtain ⟨hdet, hne⟩ := contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
  have h : ContinuousOn
      (fun x => |(positiveFrameInChart g o c (extChartAt (𝓡 3) c x)).det|⁻¹ * f x)
      (extChartAt (𝓡 3) c).source :=
    (((hdet.continuousOn.comp (continuousOn_extChartAt c) (extChartAt (𝓡 3) c).mapsTo).abs).inv₀
      fun x hx => abs_ne_zero.2 (hne _ ((extChartAt (𝓡 3) c).map_source hx))).mul hf.continuousOn
  refine h.congr fun x hx => ?_
  rw [smul_eq_mul, ← mul_assoc, chartJac_mul_volumeDensity hx]

variable [T2Space M] [CompactSpace M]

/-- **A continuous function times the volume has its integral.** -/
theorem IsVolumeCoefficient.isIntegralOverConfigurations (hF : IsVolumeCoefficient g o F f)
    (hf : Continuous f) : IsIntegralOverConfigurations o F (volumeIntegral g o f) := by
  classical
  intro ρ hρ
  set D := fun x => volumeDensity g o x * f x with hD
  have hDc := isContinuousDensity_volumeDensity_mul (g := g) (o := o) hf
  let e := MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))
  have he : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 3))
  have hdom : ∀ c : Fin 1 → M,
      configurationChartDomain c = e ⁻¹' (extChartAt (𝓡 3) (c 0)).target := fun c => by
    ext y
    exact ⟨fun hy => hy.1 0, fun hy => ⟨fun v => by rw [Subsingleton.elim v 0]; exact hy,
      Function.injective_of_subsingleton _⟩⟩
  have hval : ∀ c : Fin 1 → M, ∀ y ∈ configurationChartDomain c,
      weightedIntegrand o F (fun a b => ρ a b) c y =
        (ρ (c 0) ((extChartAt (𝓡 3) (c 0)).symm (e y)) *
            chartJac (𝓡 3) (c 0) ((extChartAt (𝓡 3) (c 0)).symm (e y))) •
          D ((extChartAt (𝓡 3) (c 0)).symm (e y)) := fun c y hy => by
    set x := (extChartAt (𝓡 3) (c 0)).symm (e y) with hx
    have hc : c = fun _ => c 0 := funext fun v => by rw [Subsingleton.elim v 0]
    have hxs : x ∈ (extChartAt (𝓡 3) (c 0)).source :=
      (extChartAt (𝓡 3) (c 0)).map_target (hdom c ▸ hy : y ∈ e ⁻¹' _)
    have hp : (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) = fun _ => x :=
      funext fun v => by rw [Subsingleton.elim v 0]; rfl
    simp only [weightedIntegrand, hp, Fin.prod_univ_one, smul_eq_mul, hD]
    rw [hc, mul_assoc, hF (c 0) x hxs, mul_assoc, ← chartJac_mul_volumeDensity hxs,
      congrFun hp 0]
    ring
  have hmeas : ∀ c : Fin 1 → M, MeasurableSet (configurationChartDomain c) := fun c => by
    rw [hdom]
    exact e.measurable (measurableSet_extChartAt_target (𝓡 3) (c 0))
  refine ⟨fun c => ?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ (fun y hy => (hval c y hy).symm) (hmeas c)
    rw [hdom]
    refine (he.integrableOn_comp_preimage (f := fun z => (ρ (c 0) ((extChartAt (𝓡 3) (c 0)).symm z) *
      chartJac (𝓡 3) (c 0) ((extChartAt (𝓡 3) (c 0)).symm z)) •
        D ((extChartAt (𝓡 3) (c 0)).symm z)) e.measurableEmbedding).2 ?_
    refine integrableOn_chart (𝓡 3) volume (HasCompactSupport.of_compactSpace D) hDc (c 0)
      (ρ (c 0)).contMDiff.continuous ?_
    rw [extChartAt_source]
    exact hρ (c 0)
  · have hone : ∀ c : Fin 1 → M, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => ρ a b) c y =
          chartIntegral (𝓡 3) volume D (c 0) (ρ (c 0)) := fun c => by
      rw [setIntegral_congr_fun (hmeas c) (hval c), hdom]
      exact he.setIntegral_preimage_emb e.measurableEmbedding
        (fun z => (ρ (c 0) ((extChartAt (𝓡 3) (c 0)).symm z) *
          chartJac (𝓡 3) (c 0) ((extChartAt (𝓡 3) (c 0)).symm z)) •
            D ((extChartAt (𝓡 3) (c 0)).symm z)) _
    rw [finsum_congr hone]
    refine (finsum_comp_equiv (Equiv.funUnique (Fin 1) M)
      (f := fun c => chartIntegral (𝓡 3) volume D c (ρ c))).trans ?_
    set σ := (chartPartition (𝓡 3) M).1
    refine (finsum_chartIntegral_eq (𝓡 3) volume (HasCompactSupport.of_compactSpace D) hDc
      ρ.toPartitionOfUnity id (fun i => (hρ i).trans (extChartAt_source (I := 𝓡 3) i).ge)
      σ.toPartitionOfUnity id fun i => tsupport_chartPartition i).trans ?_
    exact finsum_eq_sum_of_support_subset _ fun c hc => by
      by_contra h
      exact hc (chartIntegral_eq_zero (𝓡 3) volume D c (σ c) fun x =>
        .inl (chartPartition_eq_zero h x))

section Flat

variable (g o) in
/-- The inner product at a point of two families of tuples of forms, in a positive orthonormal
frame. -/
def flatInner {d : ℕ} (u w : ∀ x : M, Fin d → FormsAt 3 x) (x : M) : ℝ :=
  ∑ a, ⟪pointCoeff (positiveFrameMap g o x x) (u x a),
    pointCoeff (positiveFrameMap g o x x) (w x a)⟫

omit [T2Space M] [CompactSpace M] in
/-- The inner product at a point in the frame of any chart. -/
theorem flatInner_eq {d : ℕ} (u w : ∀ x : M, Fin d → FormsAt 3 x) {c x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    flatInner g o u w x = ∑ a, ⟪pointCoeff (positiveFrameMap g o c x) (u x a),
      pointCoeff (positiveFrameMap g o c x) (w x a)⟫ :=
  Finset.sum_congr rfl fun _ _ =>
    (isPosOrthoFrame_positiveFrameMap hx).inner_pointCoeff
      (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x)) _ _

variable {d : ℕ} {K : FlatFrames d M} (u w : (flatCharts g o K).sections)

omit [T2Space M] [CompactSpace M] in
/-- The inner product at a point is that of the readings. -/
theorem flatInner_eq_reading {c : Refined (EuclideanSpace ℝ (Fin 3)) M K.nhds} {x : M}
    (hx : Refined.toBase.symm x ∈ (extChartAt (𝓡 3) c).source) :
    flatInner g o (flatTuple u) (flatTuple w) x =
      ⟪(flatCharts g o K).reading c u.1 (extChartAt (𝓡 3) c (Refined.toBase.symm x)),
        (flatCharts g o K).reading c w.1 (extChartAt (𝓡 3) c (Refined.toBase.symm x))⟫ := by
  rw [reading, reading, (extChartAt (𝓡 3) c).left_inv hx,
    (flatCharts g o K).inner_coord c (Refined.toBase.symm x) (Refined.toBase.symm x) hx
      (mem_extChartAt_source _) _ (u.2.1 _) _ (w.2.1 _), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ⟪pointCoeff (positiveFrameMap g o x x) (flatTuple u x a),
      pointCoeff (positiveFrameMap g o x x) (flatTuple w x a)⟫ =
    ⟪pointCoeff (positiveFrameMap g o x x) (K.act x x (flatTuple u x) a),
      pointCoeff (positiveFrameMap g o x x) (K.act x x (flatTuple w x) a)⟫
  rw [K.act_self, K.act_self]

omit [T2Space M] [CompactSpace M] in
/-- The inner product at a point is continuous. -/
theorem continuous_flatInner : Continuous (flatInner g o (flatTuple u) (flatTuple w)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set c : Refined (EuclideanSpace ℝ (Fin 3)) M K.nhds := Refined.toBase.symm x₀
  have hO : IsOpen (Refined.toBase.symm ⁻¹' (extChartAt (𝓡 3) c).source) :=
    (isOpen_extChartAt_source c).preimage Refined.toBase.symm.continuous
  have hmem : x₀ ∈ Refined.toBase.symm ⁻¹' (extChartAt (𝓡 3) c).source :=
    mem_extChartAt_source c
  refine (ContinuousOn.congr ?_ fun x hx => flatInner_eq_reading u w hx).continuousAt
    (hO.mem_nhds hmem)
  have h : ContinuousOn (fun x => extChartAt (𝓡 3) c (Refined.toBase.symm x))
      (Refined.toBase.symm ⁻¹' (extChartAt (𝓡 3) c).source) :=
    (continuousOn_extChartAt c).comp Refined.toBase.symm.continuous.continuousOn fun x hx => hx
  exact ((u.2.2 c).continuousOn.comp h fun x hx => (extChartAt (𝓡 3) c).map_source hx).inner
    ((w.2.2 c).continuousOn.comp h fun x hx => (extChartAt (𝓡 3) c).map_source hx)

/-- **The inner product of two sections is the integral of their inner product at the points.** -/
theorem volumeIntegral_flatInner :
    volumeIntegral g o (flatInner g o (flatTuple u) (flatTuple w)) =
      (flatCharts g o K).sectionInner volume u.1 w.1 := by
  rw [sectionInner, volumeIntegral,
    ← Refined.sum_chartIntegral (U := K.nhds) volume
      (isContinuousDensity_volumeDensity_mul (continuous_flatInner u w))]
  refine Finset.sum_congr rfl fun c _ => congrArg
    (fun D => chartIntegral (𝓡 3) volume D c ((chartPartition (𝓡 3) _).1 c)) (funext fun y => ?_)
  rw [innerDensity, flatInner_eq_reading u w (c := y) (x := Refined.toBase y)
    (mem_extChartAt_source y)]
  show _ = volumeDensity g o (Refined.toBase y) * _
  rw [reading, reading, Homeomorph.symm_apply_apply,
    (extChartAt (𝓡 3) y).left_inv (mem_extChartAt_source y)]

end Flat

end Gauge.AxelrodSinger

end
