/-
The Liouville measure in smooth coordinates.
-/
import Canon.Lemmas.Manifold.LiouvilleExists

/-!
# The Liouville measure in smooth coordinates

A differentiable injective map `f` from an open subset of the model space to a manifold carries the
measure with density the square root of the Gram determinant of the form along `f` to the Liouville
measure on its image.

## Main definitions

* `FurtherNotions.HitchinFormula.gramDet`: the Gram determinant of a form along a map.

## Main results

* `FurtherNotions.HitchinFormula.measure_image_eq_lintegral`: the Liouville measure of an image.
* `FurtherNotions.HitchinFormula.mul_setLIntegral_comp_le`: integrals along a map whose density is
  bounded below.
-/

open MeasureTheory Set Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- The part of a measurable set that a map, continuous there, sends to a measurable set. -/
theorem measurableSet_inter_preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    {U : Set X} (hf : ContinuousOn f U) (hU : MeasurableSet U) {S : Set Y} (hS : MeasurableSet S) :
    MeasurableSet (U ∩ f ⁻¹' S) := by
  convert hU.subtype_image (hf.domRestrict.measurable hS) using 1
  ext y
  exact ⟨fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩, by rintro ⟨⟨z, hz⟩, hzs, rfl⟩; exact ⟨hz, hzs⟩⟩

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- The Gram determinant of the form `Ω` along the map `f`, in the vectors `b`. -/
def gramDet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ι → P) (f : P → M) (y : P) : ℝ :=
  Matrix.det fun i j => Ω (f y) (mfderiv 𝓘(ℝ, P) I f y (b i)) (mfderiv 𝓘(ℝ, P) I f y (b j))

variable {Ω} [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] (vol : LiouvilleMeasure I Ω) {f : E → M} {A : Set E}

include vol in
/-- The Liouville measure of the image of a set in one chart domain. -/
theorem measure_image_eq_lintegral_of_chart (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, MDifferentiableAt 𝓘(ℝ, E) I f y) (hinj : InjOn f A) {x : M}
    (hx : MapsTo f A (extChartAt I x).source) : MeasurableSet (f '' A) ∧
      vol.μ (f '' A) = ∫⁻ y in A, ENNReal.ofReal √(gramDet Ω (stdOrthonormalBasis ℝ E) f y) := by
  set φ := extChartAt I x with hφ
  have hs : MeasurableSet φ.source := (isOpen_extChartAt_source (I := I) x).measurableSet
  have ht : MeasurableSet φ.target := (isOpen_extChartAt_target (I := I) x).measurableSet
  -- the map in the chart
  have hd : ∀ y ∈ A, HasFDerivAt (φ ∘ f) ((mfderiv I 𝓘(ℝ, E) φ (f y)).comp
      (mfderiv 𝓘(ℝ, E) I f y)) y := fun y hy => by
    have h1 := (mdifferentiableAt_extChartAt (I := I) (x := x) (y := f y)
      (by simpa [φ] using hx hy)).hasMFDerivAt.comp y (hf y hy).hasMFDerivAt
    exact hasMFDerivAt_iff_hasFDerivAt.1 h1
  have hi : InjOn (φ ∘ f) A := fun y hy z hz h => hinj hy hz (φ.injOn (hx hy) (hx hz) h)
  have him : MeasurableSet ((φ ∘ f) '' A) :=
    measurable_image_of_fderivWithin hA (fun y hy => (hd y hy).hasFDerivWithinAt) hi
  have hpre : f '' A = φ.source ∩ φ ⁻¹' ((φ ∘ f) '' A) := by
    ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hx hy, y, hy, rfl⟩
    · rintro ⟨hm, y, hy, h⟩
      exact ⟨y, hy, φ.injOn (hx hy) hm h⟩
  have hφm : AEMeasurable φ (vol.μ.restrict φ.source) :=
    (continuousOn_extChartAt x).aemeasurable hs
  refine ⟨hpre ▸ measurableSet_inter_preimage (continuousOn_extChartAt x) hs him, ?_⟩
  have h1 : vol.μ (f '' A) = (vol.μ.restrict φ.source).map φ ((φ ∘ f) '' A) := by
    rw [Measure.map_apply_of_aemeasurable hφm him, Measure.restrict_apply' hs, inter_comm, ← hpre]
  have h2 : (φ ∘ f) '' A ∩ φ.target = (φ ∘ f) '' A := inter_eq_left.2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_source (hx hy))
  rw [h1, vol.map_chart x, withDensity_apply _ him, Measure.restrict_restrict him, h2,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
      (fun y hy => (hd y hy).hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hA fun y hy => ?_
  -- the densities
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω (f y)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I φ.symm (φ (f y))
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (f y)
  let D' : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I f y
  have hL : ∀ v, L (D v) = v := fun v => by
    have h3 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (hx hy)
    rw [I.range_eq_univ, mfderivWithin_univ] at h3
    exact DFunLike.congr_fun h3 v
  have key := sqrt_det_gram_comp (stdOrthonormalBasis ℝ E).toBasis (B.bilinearComp L L) (D.comp D')
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, hL] at key
  rw [← ENNReal.ofReal_mul (abs_nonneg _), Function.comp_apply, φ.left_inv (hx hy)]
  exact congrArg ENNReal.ofReal key.symm

variable {U : Set E} (hU : IsOpen U) (hf : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, E) I f y)
  (hinj : InjOn f U)

include hU hf hinj in
/-- **The Liouville measure in smooth coordinates**: the measure of the image of a set is the
integral over the set of the square root of the Gram determinant. -/
theorem measure_image_eq_lintegral (hA : MeasurableSet A) (hAU : A ⊆ U) :
    vol.μ (f '' A) = ∫⁻ y in A, ENNReal.ofReal √(gramDet Ω (stdOrthonormalBasis ℝ E) f y) := by
  -- countably many chart domains suffice
  have hc : ContinuousOn f U := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  let V : M → Set E := fun x => U ∩ f ⁻¹' (extChartAt I x).source
  have hV : ∀ x, IsOpen (V x) := fun x => hc.isOpen_inter_preimage hU (isOpen_extChartAt_source x)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have hA' : A ⊆ ⋃ x ∈ T, V x := fun y hy => by
    rw [hTU]
    exact mem_iUnion.2 ⟨f y, hAU hy, mem_extChartAt_source (f y)⟩
  rcases T.eq_empty_or_nonempty with rfl | hT0
  · obtain rfl : A = ∅ := by simpa using hA'
    simp
  obtain ⟨e, rfl⟩ := hT.exists_eq_range hT0
  -- pieces of the set that lie over one chart domain
  let B : ℕ → Set E := fun k => A ∩ disjointed (fun k => V (e k)) k
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    hA.inter (.disjointed (fun k => (hV (e k)).measurableSet) k)
  have hBV : ∀ k, B k ⊆ V (e k) := fun k => inter_subset_right.trans (disjointed_subset _ k)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    (disjoint_disjointed (fun k => V (e k)) hij).mono inter_subset_right inter_subset_right
  have hAB : A = ⋃ k, B k := by
    rw [← inter_iUnion, iUnion_disjointed, eq_comm, inter_eq_left]
    simpa using hA'
  have key := fun k => measure_image_eq_lintegral_of_chart vol (hB k)
    (fun y hy => hf y (hBV k hy).1) (hinj.mono fun y hy => (hBV k hy).1) fun y hy => (hBV k hy).2
  have hd : Pairwise (Function.onFun Disjoint fun k => f '' B k) := fun i j hij =>
    (hBd hij).image hinj (fun y hy => (hBV i hy).1) fun y hy => (hBV j hy).1
  conv_rhs => rw [hAB]
  rw [lintegral_iUnion hB hBd, ← tsum_congr fun k => (key k).2,
    ← measure_iUnion hd fun k => (key k).1, ← image_iUnion, ← hAB]

include hU hf hinj in
/-- **Integrals in smooth coordinates** whose density is at least `c`. -/
theorem mul_setLIntegral_comp_le {c : ℝ}
    (hc : ∀ y ∈ U, c ≤ √(gramDet Ω (stdOrthonormalBasis ℝ E) f y)) {h : M → ℝ≥0∞}
    (hh : Measurable h) : ENNReal.ofReal c * ∫⁻ y in U, h (f y) ≤ ∫⁻ m, h m ∂vol.μ := by
  have hcont : ContinuousOn f U := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hfm : AEMeasurable f (volume.restrict U) := hcont.aemeasurable hU.measurableSet
  rw [← lintegral_map' hh.aemeasurable hfm, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' (Measure.le_iff.2 fun S hS => ?_) le_rfl
  have hm := measurableSet_inter_preimage hcont hU.measurableSet hS
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hfm hS,
    Measure.restrict_apply' hU.measurableSet, inter_comm, smul_eq_mul, ← setLIntegral_const]
  refine (setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal (hc y hy.1)).trans ?_
  rw [← measure_image_eq_lintegral vol hU hf hinj hm inter_subset_left]
  exact measure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)

end FurtherNotions.HitchinFormula
