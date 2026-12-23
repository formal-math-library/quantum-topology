/-
The measure of cones over the line times the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# The measure of cones over a cobordism

Functions over an open part of `ℝ × S³` are extended to the rays in `ℝ × ℝ⁴`.  When this part is the
complement of the surface and a sheet in an orbifold, the extensions are small in `L²` on compact
sets if the functions are so over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.coneMeasure`: the measure of `ℝ × ℝ⁴`.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.tendsto_eLpNorm_of_le`: the norms in `L²`.
* `FurtherProofs.Orbifold.IsCobordism.aestronglyMeasurable_extend`: measurable functions.
-/

open scoped Manifold Quaternion Topology NNReal ENNReal Pointwise
open Set Filter MeasureTheory SingularInstanton
open Quaternion (linearIsometryEquivTuple)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The volume of the part of a cone in a ball. -/
private theorem volume_cone_le {b : ℝ} (hb : 0 < b) {B : Set (EuclideanSpace ℝ (Fin 4))}
    (hB : MeasurableSet B) : volume {x : EuclideanSpace ℝ (Fin 4) | x ≠ 0 ∧ ‖x‖ < b ∧
      ‖x‖⁻¹ • x ∈ B} ≤ ENNReal.ofReal (b ^ 4) *
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val B := by
  have h1 : {x : EuclideanSpace ℝ (Fin 4) | x ≠ 0 ∧ ‖x‖ < b ∧ ‖x‖⁻¹ • x ∈ B} ⊆
      b • (Ioo (0 : ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' B :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) := by
    rintro x ⟨hx0, hxb, hx⟩
    have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine mem_smul_set.2 ⟨(b⁻¹ * ‖x‖) • ‖x‖⁻¹ • x, smul_mem_smul ⟨by positivity, ?_⟩
      ⟨⟨‖x‖⁻¹ • x, ?_⟩, hx, rfl⟩, ?_⟩
    · rwa [inv_mul_lt_iff₀ hb, mul_one]
    · simp [norm_smul, h2.ne']
    · rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul,
        mul_inv_cancel₀ h2.ne', one_smul]
  refine (measure_mono h1).trans ?_
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hb 4),
    Measure.map_apply measurable_subtype_coe hB,
    Measure.toSphere_apply' _ (measurable_subtype_coe hB), finrank_euclideanSpace_fin]
  gcongr
  exact le_mul_of_one_le_left zero_le (by norm_num)

section Cone

/-- The point of `ℝ × S³` on a ray. -/
private def ray (q : ℝ × ℍ[ℝ]) : ℝ × EuclideanSpace ℝ (Fin 4) :=
  (q.1, linearIsometryEquivTuple (‖q.2‖⁻¹ • q.2))

/-- The measure of `ℝ × ℝ⁴`, with quaternions as points of `ℝ⁴`. -/
def coneMeasure [MeasurableSpace ℍ[ℝ]] : Measure (ℝ × ℍ[ℝ]) :=
  (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 4))).map
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      linearIsometryEquivTuple.symm.toContinuousLinearEquiv)

variable [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]]

theorem isAddHaarMeasure_coneMeasure : coneMeasure.IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 4))).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddHaarMeasure
  exact ContinuousLinearEquiv.isAddHaarMeasure_map _ _

private theorem measurable_ray : Measurable ray :=
  measurable_fst.prodMk (linearIsometryEquivTuple.continuous.measurable.comp
    (measurable_snd.norm.inv.smul measurable_snd))

private theorem coneMeasure_le {b : ℝ} (hb : 0 < b) {B : Set (ℝ × EuclideanSpace ℝ (Fin 4))}
    (hB : MeasurableSet B) : coneMeasure {q | q.2 ≠ 0 ∧ ‖q.2‖ < b ∧ ray q ∈ B} ≤
      ENNReal.ofReal (b ^ 4) * cylinderMeasure B := by
  have h1 : MeasurableSet {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ ‖q.2‖ < b ∧ ray q ∈ B} :=
    (measurable_snd (measurableSet_singleton (0 : ℍ[ℝ])).compl).inter
      ((measurableSet_lt measurable_snd.norm measurable_const).inter (measurable_ray hB))
  have h2 := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    linearIsometryEquivTuple.symm.toContinuousLinearEquiv).continuous.measurable
  rw [coneMeasure, Measure.map_apply h2 h1, cylinderMeasure, Measure.prod_apply hB,
    Measure.volume_eq_prod, Measure.prod_apply (h2 h1),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => le_of_eq_of_le (congrArg _ ?_)
    (volume_cone_le hb (measurable_prodMk_left hB))
  ext x
  change linearIsometryEquivTuple.symm x ≠ 0 ∧ ‖linearIsometryEquivTuple.symm x‖ < b ∧
    (t, linearIsometryEquivTuple (‖linearIsometryEquivTuple.symm x‖⁻¹ •
      linearIsometryEquivTuple.symm x)) ∈ B ↔ x ≠ 0 ∧ ‖x‖ < b ∧ (t, ‖x‖⁻¹ • x) ∈ B
  rw [LinearIsometryEquiv.norm_map, map_smul, LinearIsometryEquiv.apply_symm_apply, ne_eq,
    LinearIsometryEquiv.map_eq_zero_iff]

end Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

namespace IsCobordism

/-- Compact sets over the complement of surface and sheet. -/
private theorem exists_isCompact (h : IsCobordism V G A₀ R F r) {K : Set (ℝ × ℍ[ℝ])}
    (hK : IsCompact K) (hKV : ∀ q ∈ K, q.2 ∈ V q.1) :
    ∃ L : Set X, IsCompact L ∧ ∀ x, r x ∈ K → x ∈ L := by
  refine hK.induction_on (p := fun S => ∃ L : Set X, IsCompact L ∧ ∀ x, r x ∈ S → x ∈ L)
    ⟨∅, isCompact_empty, fun _ hx => hx⟩ (fun S S' hS ⟨L, hL, hLS⟩ => ⟨L, hL, fun x hx =>
      hLS x (hS hx)⟩) (fun S S' ⟨L, hL, hLS⟩ ⟨L', hL', hLS'⟩ => ⟨L ∪ L', hL.union hL', fun x hx =>
        hx.imp (hLS x) (hLS' x)⟩) fun q hq => ?_
  obtain ⟨x, hx⟩ := h.mem_range (hKV q hq)
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  have hy : (r (proj y)).2 ∈ V (r (proj y)).1 := hx ▸ hKV q hq
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h.isReading.exists_section hy
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨N, hN, hyN⟩ := exists_compact_mem_nhds y
  have e : Ψ (r (proj y)) = extChartAt I y y := h0.self_of_nhds
  have h2 : Tendsto (fun q => (extChartAt I y).symm (Ψ q)) (𝓝 (r (proj y))) (𝓝 y) := by
    have h2 := ContinuousAt.comp (g := (extChartAt I y).symm) (f := Ψ) (x := r (proj y))
      (e ▸ continuousAt_extChartAt_symm y) hΨ.continuousAt
    rwa [ContinuousAt, Function.comp_apply, e, extChartAt_to_inv] at h2
  have h3 : ∀ᶠ q' in 𝓝 (r (proj y)), r (proj ((extChartAt I y).symm (Ψ q'))) =
      (q'.1, ‖q'.2‖⁻¹ • q'.2) ∧ (extChartAt I y).symm (Ψ q') ∈ N := h1.and (h2 hyN)
  rw [hx] at h3
  refine ⟨_, mem_nhdsWithin_of_mem_nhds h3, proj '' N, hN.image continuous_proj,
    fun x ⟨hx1, hx2⟩ => ⟨_, hx2, h.injective (hx1.trans ?_)⟩⟩
  rw [h.norm_eq_one, inv_one, one_smul]

variable [MeasurableSpace ℍ[ℝ]] [BorelSpace ℍ[ℝ]] [MeasurableSpace X] [BorelSpace X]

/-- Compact sets of cones over the complement of surface and sheet. -/
private theorem exists_map_ray_le (h : IsCobordism V G A₀ R F r)
    {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K) (hKV : ∀ q ∈ K, ‖q.2‖⁻¹ • q.2 ∈ V q.1) :
    ∃ L : Set X, IsCompact L ∧ ∃ C : ℝ≥0, (coneMeasure.restrict K).map ray ≤ (C : ℝ≥0∞) •
      (T.volume.restrict L).map fun x => ((r x).1, linearIsometryEquivTuple (r x).2) := by
  have h0 (q) (hq : q ∈ K) : q.2 ≠ 0 := fun h0 => by
    simpa [h0] using h.isSmoothPart.norm_eq_one (hKV q hq)
  have h1 : ContinuousOn (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) K :=
    continuousOn_fst.prodMk ((continuousOn_snd.norm.inv₀ fun q hq =>
      norm_ne_zero_iff.2 (h0 q hq)).smul continuousOn_snd)
  obtain ⟨L, hL, hLK⟩ := h.exists_isCompact (hK.image_of_continuousOn h1) (by
    rintro _ ⟨q, hq, rfl⟩
    exact hKV q hq)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn continuousOn_snd
  have h2 : IsCompact (ray '' K) := hK.image_of_continuousOn (h1.fst.prodMk
    (linearIsometryEquivTuple.continuous.comp_continuousOn h1.snd))
  have h3 : ray '' K ⊆ (cobordismSpaces V G).part := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ V q.1) (linearIsometryEquivTuple.symm_apply_apply _)).mpr (hKV q hq)
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuousOn
    (((h.isSmoothPart.continuousOn h.isSmoothPart.isSmoothOver_density).mono h3).inv₀
      fun q hq => (h.isSmoothPart.density_pos (h3 hq)).ne')
  refine ⟨L, hL, Real.toNNReal ((|b| + 1) ^ 4) * C.toNNReal, Measure.le_iff.2 fun B hB => ?_⟩
  have hm := h.isVolume.measurableEmbedding.measurable
  have h4 : MeasurableSet (B ∩ ray '' K) := hB.inter h2.measurableSet
  have h5 : cylinderMeasure (B ∩ ray '' K) ≤ C.toNNReal * T.volume.restrict L
      ((fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) ⁻¹' B) := by
    have h5 : (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) ⁻¹' (B ∩ ray '' K) ⊆
        (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) ⁻¹' B ∩ L := by
      rintro x ⟨hx, q, hq, hqx⟩
      refine ⟨hx, hLK x ⟨q, hq, Prod.ext (Prod.ext_iff.1 hqx).1 ?_⟩⟩
      exact linearIsometryEquivTuple.injective (Prod.ext_iff.1 hqx).2
    rw [Measure.restrict_apply (hm hB)]
    refine le_trans ?_ (mul_le_mul_right (measure_mono h5) _)
    rw [← Measure.map_apply hm h4, h.isVolume.map_eq, withDensity_apply _ h4,
      Measure.restrict_restrict h4, inter_eq_left.2 (inter_subset_right.trans h3),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_one]
    refine setLIntegral_mono' h4 fun q hq => ?_
    have h6 := h.isSmoothPart.density_pos (h3 hq.2)
    have h7 := (inv_le_iff_one_le_mul₀ h6).1 ((le_abs_self _).trans (hC q hq.2))
    exact (ENNReal.one_le_ofReal.2 h7).trans_eq (ENNReal.ofReal_mul' h6.le)
  rw [Measure.map_apply measurable_ray hB, Measure.restrict_apply (measurable_ray hB),
    Measure.smul_apply, Measure.map_apply hm hB, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  refine (measure_mono fun q hq => ?_).trans ((coneMeasure_le (b := |b| + 1) (by positivity)
    h4).trans (mul_le_mul_right h5 _))
  exact ⟨h0 q hq.2, ((hb q hq.2).trans (le_abs_self b)).trans_lt (lt_add_one _), hq.1,
    mem_image_of_mem _ hq.2⟩

/-- Functions on cones which are bounded by functions on the orbifold that tend to zero. -/
theorem tendsto_eLpNorm_of_le
    (h : IsCobordism V G A₀ R F r) {e : ℕ → X → ℝ} (hem : ∀ k, AEStronglyMeasurable (e k) T.volume)
    (he : ∀ L, IsCompact L → Tendsto (fun k => eLpNorm (e k) 2 (T.volume.restrict L)) atTop (𝓝 0))
    {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K) (hKV : ∀ q ∈ K, ‖q.2‖⁻¹ • q.2 ∈ V q.1)
    {W : Type*} [NormedAddCommGroup W] {f : ℕ → ℝ × ℍ[ℝ] → W} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k, ∀ q ∈ K, ∀ x, r x = (q.1, ‖q.2‖⁻¹ • q.2) → ‖f k q‖ ≤ c * e k x) :
    Tendsto (fun k => eLpNorm (f k) 2 (coneMeasure.restrict K)) atTop (𝓝 0) := by
  obtain ⟨L, hL, C, hC⟩ := h.exists_map_ray_le hK hKV
  have h1 := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal c * (C : ℝ≥0∞) ^ (1 / 2 : ℝ≥0∞).toReal) (he L hL)
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top)))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => ?_
  have hm := h.isVolume.measurableEmbedding
  set ρ : X → ℝ × EuclideanSpace ℝ (Fin 4) := fun x => ((r x).1, linearIsometryEquivTuple (r x).2)
  have h2 (x : X) : Function.extend ρ (e k) 0 (ρ x) = e k x := hm.injective.extend_apply _ _ _
  have h3 : AEStronglyMeasurable (Function.extend ρ (e k) 0) ((T.volume.restrict L).map ρ) :=
    hm.aestronglyMeasurable_map_iff.2 ((hem k).restrict.congr (.of_forall fun x => (h2 x).symm))
  have h4 : eLpNorm (Function.extend ρ (e k) 0) 2 ((coneMeasure.restrict K).map ray) ≤
      (C : ℝ≥0∞) ^ (1 / 2 : ℝ≥0∞).toReal * eLpNorm (e k) 2 (T.volume.restrict L) := by
    refine (eLpNorm_le_of_measure_le_smul hC).trans_eq ?_
    rw [hm.eLpNorm_map_measure, smul_eq_mul, show Function.extend ρ (e k) 0 ∘ ρ = e k
      from funext h2]
  rw [eLpNorm_map_measure (h3.mono_ac (Measure.absolutelyContinuous_of_le_smul hC))
    measurable_ray.aemeasurable] at h4
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := c) (ae_restrict_of_forall_mem hK.measurableSet
    fun q hq => ?_) 2).trans ((mul_le_mul_right h4 _).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨x, hx⟩ := h.mem_range (hKV q hq)
  have h5 : ray q = ρ x :=
    congrArg (fun z : ℝ × ℍ[ℝ] => (z.1, linearIsometryEquivTuple z.2)) hx.symm
  rw [Function.comp_apply, h5, h2]
  exact (hf k q hq x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

/-- Measurable functions on the orbifold are measurable on cones. -/
theorem aestronglyMeasurable_extend (h : IsCobordism V G A₀ R F r) {u : X → ℍ[ℝ]}
    (hu : AEStronglyMeasurable u T.volume) : AEStronglyMeasurable
      (fun q : ℝ × ℍ[ℝ] => Function.extend r u 0 (q.1, ‖q.2‖⁻¹ • q.2))
        (coneMeasure.restrict {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1}) := by
  have hm := h.isVolume.measurableEmbedding
  set ρ : X → ℝ × EuclideanSpace ℝ (Fin 4) := fun x => ((r x).1, linearIsometryEquivTuple (r x).2)
  have h1 (x : X) : Function.extend ρ u 0 (ρ x) = u x := hm.injective.extend_apply _ _ _
  have h2 : AEStronglyMeasurable (Function.extend ρ u 0) (T.volume.map ρ) :=
    hm.aestronglyMeasurable_map_iff.2 (hu.congr (.of_forall fun x => (h1 x).symm))
  have h3 : (coneMeasure.restrict {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1}).map ray ≪ T.volume.map ρ := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [Measure.map_apply hm.measurable hB, measure_eq_zero_iff_ae_notMem] at h0
    have h4 : cylinderMeasure (B ∩ (cobordismSpaces V G).part) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 ((h.isVolume.ae_of_ae (P := (· ∉ B)) h0).mono
        fun p hp hpB => hp hpB.2 hpB.1)
    rw [Measure.map_apply measurable_ray hB, Measure.restrict_apply (measurable_ray hB)]
    refine measure_mono_null (fun q hq => mem_iUnion.2 ?_) (measure_iUnion_null fun n : ℕ =>
      le_zero_iff.1 ((coneMeasure_le (b := n + 1) (by positivity)
        (hB.inter h.isSmoothPart.measurableSet)).trans_eq (by rw [h4, mul_zero])))
    obtain ⟨n, hn⟩ := exists_nat_gt ‖q.2‖
    refine ⟨n, fun h0 => ?_, hn.trans (lt_add_one _), hq.1, ?_⟩
    · have h5 := h.isSmoothPart.norm_eq_one hq.2
      simp [h0] at h5
    · exact (congrArg (· ∈ V q.1) (linearIsometryEquivTuple.symm_apply_apply _)).mpr hq.2
  refine ((h2.mono_ac h3).comp_measurable measurable_ray).congr
    (ae_restrict_of_forall_mem h.isReading.isOpen.measurableSet fun q hq => ?_)
  obtain ⟨x, hx⟩ := h.mem_range hq
  have h5 : ray q = ρ x :=
    congrArg (fun z : ℝ × ℍ[ℝ] => (z.1, linearIsometryEquivTuple z.2)) hx.symm
  rw [Function.comp_apply, h5, h1]
  exact (h.injective.extend_apply u 0 x).symm.trans (congrArg _ hx)

end IsCobordism

end FurtherProofs.Orbifold
