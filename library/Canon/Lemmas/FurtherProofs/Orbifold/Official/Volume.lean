/-
The volume of a bifold metric in a chart.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Volume

/-!
# The volume of a bifold

On sets of regular points where a chart is injective, the volume of a bifold metric has the root of
the determinant of the Gram matrix for its density.

## Main results

* `FurtherProofs.Orbifold.Official.map_withDensity_chart`: the volume in a chart.
* `FurtherProofs.Orbifold.Official.integral_inner_toForm`: the pairing of one-forms.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set InstantonWeb MeasureTheory GaugeAnalysis.ConvexCharts
open FurtherProofs.InstantonKnot.Official (formValue formValue_apply baseChart mem_baseChart)
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.Orbifold.Official

open BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {S : Set M}
  {A : BifoldAtlas n I M S} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- The volume of the regular part as a manifold is that of the bifold. -/
private theorem measurePreserving_coe : MeasurePreserving
    (fun q : regularPart A => (toRegular A q).1)
    (InstantonKnot.Official.frameCover (I := I) (metric (disjoint_regularPart A) g)
      (isOriented_atlas (disjoint_regularPart A) ho)
        fun p => p.convex_domain).toMetricFrame.volume (metricFrame g ho hA).volume := by
  have : SecondCountableTopology (regularPart A) :=
    (toRegular A).isInducing.secondCountableTopology
  have : LocallyCompactSpace (regularPart A) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨R, hR, hm, h, -⟩ := (isIsometry_toRegular (I := I) g ho hA).exists_regauge
  have h1 := h.map_restrict
  rw [InstantonKnot.MetricFrame.volume_regauge] at h1
  refine (metricFrame g ho hA).measurePreserving_val.comp
    ⟨(toRegular A).continuous.measurable, ?_⟩
  simpa using h1

/-- The volume in a piece of a chart. -/
private theorem map_withDensity_piece (p : Piece A (regularPart A)) {K : Set (Coord n)}
    (hK : MeasurableSet K) (hKp : K ⊆ p.domain) :
    Measure.map (fun x => (A.chart p.index x : Bifold A)) ((volume.restrict K).withDensity fun x =>
      ENNReal.ofReal (√(g.gram p.index x).det)) =
        (metricFrame g ho hA).volume.restrict (A.chart p.index '' K) := by
  set f : Coord n → Bifold A := fun x => A.chart p.index x
  set μ := (volume.restrict p.domain).withDensity fun x =>
    ENNReal.ofReal (√(g.gram p.index x).det)
  have hp : MeasurableSet p.domain := p.isOpen_domain.measurableSet
  have hd : ∀ᵐ x ∂μ, x ∈ p.domain :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hp)
  have hf : ContinuousOn f p.domain :=
    (A.continuousOn_chart p.index).mono fun x hx => (p.isRegularPoint hx).1
  have hfμ : AEMeasurable f μ := (hf.aemeasurable hp).mono_ac (withDensity_absolutelyContinuous _ _)
  have hfc {x : Coord n} (hx : x ∈ p.domain) : (toRegular A (p.chart x)).1 = f x := p.coe_chart hx
  have hi (L : Set (Coord n)) (hL : L ⊆ p.domain) :
      (fun q : regularPart A => (toRegular A q).1) ⁻¹' (f '' L) = p.chart '' L := by
    ext q
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, Subtype.ext ((hfc (hL hx)).trans h)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hfc (hL hx)).symm⟩
  -- the whole piece
  have h1 : Measure.map f μ = (metricFrame g ho hA).volume.restrict (f '' p.domain) := by
    have hv := measurePreserving_coe (I := I) g ho hA
    have h2 := InstantonKnot.Official.map_withDensity_chart (I := I)
      (metric (disjoint_regularPart A) g) (isOriented_atlas (disjoint_regularPart A) ho)
        (fun p => p.convex_domain) p
    have h3 : AEMeasurable p.chart μ :=
      (((atlas A _ (disjoint_regularPart A)).continuousOn_chart p).aemeasurable hp).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have h4 : MeasurableSet (f '' p.domain) :=
      (A.isOpen_image p.index _ p.isOpen_domain fun x hx => (p.isRegularPoint hx).1).measurableSet
    rw [← hv.map_eq, Measure.restrict_map hv.measurable h4, hi _ subset_rfl]
    refine Eq.trans ?_ (congrArg (Measure.map _) h2)
    refine Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable hv.measurable.aemeasurable h3).symm
    exact Measure.map_congr (hd.mono fun x hx => (hfc hx).symm)
  have hs : MeasurableSet (f '' K) := hK.image_of_continuousOn_injOn (hf.mono hKp)
    (p.injOn_chart.mono hKp)
  have h2 := congrArg (Measure.restrict · (f '' K)) h1
  simp only [Measure.restrict_restrict_of_subset (image_mono hKp),
    Measure.restrict_map_of_aemeasurable hfμ hs] at h2
  refine Eq.trans (congrArg (Measure.map f) ?_) h2
  have h3 : f ⁻¹' (f '' K) =ᵐ[μ] K := by
    filter_upwards [hd] with x hx
    refine propext ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨y, hy, h⟩
    rwa [← p.injOn_chart (hKp hy) hx h]
  rw [Measure.restrict_congr_set h3, restrict_withDensity hK,
    Measure.restrict_restrict_of_subset hKp]

/-- **The volume in a chart.** -/
theorem map_withDensity_chart {i : A.Index} {K : Set (Coord n)} (hK : MeasurableSet K)
    (hKr : ∀ x ∈ K, A.IsRegularPoint i x) (hKi : InjOn (A.chart i) K) :
    Measure.map (fun x => (A.chart i x : Bifold A)) ((volume.restrict K).withDensity fun x =>
      ENNReal.ofReal (√(g.gram i x).det)) =
        (metricFrame g ho hA).volume.restrict (A.chart i '' K) := by
  let f : Coord n → Bifold A := A.chart i
  change Measure.map f _ = (metricFrame g ho hA).volume.restrict (f '' K)
  obtain rfl | hK0 := K.eq_empty_or_nonempty
  · simp
  have h1 (x : K) : ∃ p : Piece A (regularPart A), p.index = i ∧ (x : Coord n) ∈ p.domain := by
    obtain ⟨p, hp, hx, -⟩ := exists_piece (O := regularPart A) (hKr x x.2)
      (fun h => (A.chart_mem_iff i x (hKr x x.2).1).1 h (hKr x x.2).2) Filter.univ_mem
    exact ⟨p, hp, hx⟩
  choose p hp hpx using h1
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.countable_cover_nhds fun x : K =>
    continuous_subtype_val.continuousAt.preimage_mem_nhds ((p x).isOpen_domain.mem_nhds (hpx x))
  have htK {x : Coord n} (hx : x ∈ K) : ∃ y ∈ t, x ∈ (p y).domain := by
    simpa using (htU.symm ▸ mem_univ (⟨x, hx⟩ : K) :
      (⟨x, hx⟩ : K) ∈ ⋃ y ∈ t, Subtype.val ⁻¹' (p y).domain)
  obtain ⟨s, rfl⟩ := ht.exists_eq_range ((htK hK0.some_mem).imp fun _ h => h.1)
  -- a disjoint union of parts of the pieces
  let L (m : ℕ) : Set (Coord n) := K ∩ disjointed (fun m => (p (s m)).domain) m
  have hL : ⋃ m, L m = K := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    intro x hx
    obtain ⟨_, ⟨m, rfl⟩, h⟩ := htK hx
    exact mem_iUnion.2 ⟨m, h⟩
  have hLK (m : ℕ) : L m ⊆ K := inter_subset_left
  have hLm (m : ℕ) : MeasurableSet (L m) :=
    hK.inter (.disjointed (fun m => (p (s m)).isOpen_domain.measurableSet) m)
  have hLd : Pairwise (Function.onFun Disjoint L) := fun a b hab =>
    (disjoint_disjointed _ hab).mono inter_subset_right inter_subset_right
  have hf : ContinuousOn f K := (A.continuousOn_chart i).mono fun x hx => (hKr x hx).1
  have h2 (m : ℕ) := map_withDensity_piece (I := I) g ho hA (p (s m)) (hLm m)
    (inter_subset_right.trans (disjointed_subset _ m))
  simp only [hp] at h2
  have h3 : volume.restrict K = Measure.sum fun m => volume.restrict (L m) := by
    rw [← Measure.restrict_iUnion hLd hLm, hL]
  have h4 : f '' K = ⋃ m, f '' L m := by
    rw [← image_iUnion, hL]
  rw [h4, Measure.restrict_iUnion, h3, withDensity_sum, Measure.map_sum]
  · exact congrArg Measure.sum (funext h2)
  · rw [← withDensity_sum, ← h3]
    exact (hf.aemeasurable hK).mono_ac (withDensity_absolutelyContinuous _ _)
  · exact fun a b hab => disjoint_image_image fun x hx y hy h =>
      disjoint_left.1 (hLd hab) hx (hKi (hLK a hx) (hLK b hy) h ▸ hy)
  · exact fun m => (hLm m).image_of_continuousOn_injOn (hf.mono (hLK m)) (hKi.mono (hLK m))

/-- **The pairing of one-forms** as an integral in a chart. -/
theorem integral_inner_toForm {P : BifoldBundle A} {B a b : FrameOneForm A} (hB : P.IsConnection B)
    (ha : P.IsOneForm a) (hb : P.IsOneForm b) {i : A.Index} {K : Set (Coord n)} (hK : IsCompact K)
    (hKr : ∀ x ∈ K, A.IsRegularPoint i x) (hKi : InjOn (A.chart i) K)
    (h0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) :
    ∫ p, ⟪toForm g hA a p, toForm g hA b p⟫ ∂(metricFrame g ho hA).volume =
      (∫ x in K, InstantonWeb.Perturbation.innerDensity g i a b x) / 4 := by
  let φ : Bifold A → ℝ := fun p => ⟪toForm g hA a p, toForm g hA b p⟫
  let f : Coord n → Bifold A := A.chart i
  have hφ : Continuous φ := ((isSmooth_toForm g ho hA hB ha).contMDiff_inner
    (isSmooth_toForm g ho hA hB hb)).continuous
  have hφ0 (p : Bifold A) (hp : p ∉ f '' K) : φ p = 0 := by
    have h1 : toForm g hA b p = 0 := by
      have hx := inv_spec (mem_baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g)
        (isOriented_overAtlas A) (fun i => hA i.1) (OrbifoldSpace.lift p : Over A))
      ext j : 1
      show spinCLM (formValue (overForm b) (baseChart (I := 𝓘(ℝ, Coord n)) (overMetric g)
        (isOriented_overAtlas A) (fun i => hA i.1) (OrbifoldSpace.lift p : Over A))
          (OrbifoldSpace.lift p) _) = 0
      have h2 {i : charts A} {x : Coord n} (hx : x ∈ A.domain i)
          (h : Over.mk i x = OrbifoldSpace.lift p) : overForm b i x = 0 := by
        have h3 := chart_coord (Over.mk i x)
        rw [Over.index_mk, Over.coord_mk hx, h, OrbifoldSpace.proj_lift] at h3
        exact h0 i x hx (by rwa [h3])
      rw [formValue_apply, h2 hx.1 hx.2]
      simp
    simp only [φ, h1, inner_zero_right]
  have hf : ContinuousOn f K := (A.continuousOn_chart i).mono fun x hx => (hKr x hx).1
  have hdet : ContinuousOn (fun x => Real.sqrt (g.gram i x).det) K :=
    Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
        (g.contDiffOn_gram i μ ν).continuousOn.mono fun x hx => (hKr x hx).1))
  have h1 : Measure.map f _ = (metricFrame g ho hA).volume.restrict (f '' K) :=
    map_withDensity_chart (I := I) g ho hA hK.measurableSet hKr hKi
  change ∫ p, φ p ∂_ = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hφ0, ← h1, integral_map
    ((hf.aemeasurable hK.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _))
      hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀
        (hdet.aemeasurable hK.measurableSet).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have h2 : φ (f x) = _ := inner_toForm g hA ha hb (hKr x hx).1
  simp only [h2, InstantonWeb.Perturbation.innerDensity,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, mul_div_assoc]

end FurtherProofs.Orbifold.Official
