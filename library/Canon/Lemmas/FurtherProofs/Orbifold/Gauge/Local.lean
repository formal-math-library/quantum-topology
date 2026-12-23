/-
Sections with small support over orbifolds as sections over the manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable

/-!
# Sections with small support over orbifolds

Let finitely many moves act on the open set `W` of the manifold over an orbifold.  A smooth section
over the orbifold with compact support in the image of `W` is zero outside this image, so it gives a
smooth section over the manifold with compact support in `W`.  Integrals and norms differ by a
constant factor.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.isCompact_inter_preimage`: the part of `W`
  over a compact set.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.indicator_comp_proj`: the smooth section over the
  manifold.
* `FurtherProofs.Orbifold.MetricFrame.setIntegral_comp_proj`,
  `FurtherProofs.Orbifold.MetricFrame.eLpNorm_indicator_comp_proj`: integrals and norms.
* `FurtherProofs.Orbifold.exists_partition_isUniformized`: partitions of unity by functions with
  small support.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {W : Set (Cover I X)} {s : Finset (Move I X)}

namespace OrbifoldSpace.IsUniformized

variable [T2Space X] (h : IsUniformized W s) {K : Set X}
include h

/-- **The part of the set over a compact set** in its image is compact. -/
theorem isCompact_inter_preimage (hK : IsCompact K) (hKW : K ⊆ proj '' W) :
    IsCompact (W ∩ proj ⁻¹' K) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := Cover I X) I
  obtain ⟨L, hLW, hL, hKL⟩ : ∃ L ⊆ W, IsCompact L ∧ K ⊆ proj '' L := by
    refine hK.induction_on (p := fun K => ∃ L ⊆ W, IsCompact L ∧ K ⊆ proj '' L)
      ⟨∅, empty_subset _, isCompact_empty, empty_subset _⟩
      (fun _ _ hst ⟨L, h1, h2, h3⟩ => ⟨L, h1, h2, hst.trans h3⟩)
      (fun _ _ ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩ => ⟨L ∪ L', union_subset h1 h1', h2.union h2', by
        rw [image_union]; exact union_subset_union h3 h3'⟩) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hKW hx
    obtain ⟨L, hL, h1, h2⟩ := exists_compact_subset h.isOpen hy
    exact ⟨proj '' L, mem_nhdsWithin_of_mem_nhds
      (isOpenMap_proj.image_mem_nhds (mem_interior_iff_mem_nhds.1 h1)), L, h2, hL, subset_rfl⟩
  have h1 : W ∩ proj ⁻¹' K = (⋃ m ∈ s, move m '' L) ∩ proj ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      obtain ⟨u, hu, huy⟩ := hKL hyK
      obtain ⟨m, hm, hmy⟩ := h.surjOn (hLW hu) ⟨hy, huy.symm⟩
      exact ⟨mem_iUnion₂.2 ⟨m, hm, u, hu, hmy⟩, hyK⟩
    · rintro ⟨hy, hyK⟩
      obtain ⟨m, hm, u, hu, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨h.mapsTo hm (hLW hu), hyK⟩
  rw [h1]
  exact (s.isCompact_biUnion fun m hm => hL.image_of_continuousOn ((move m).continuousOn.mono
    (hLW.trans (h.subset_source hm)))).inter_right (hK.isClosed.preimage continuous_proj)

variable {V : Type*} [AddGroup V] {f : X → V} (hc : HasCompactSupport f)
  (hf : tsupport f ⊆ proj '' W)
include hc hf

theorem tsupport_indicator_comp_proj_subset :
    tsupport (W.indicator (f ∘ proj)) ⊆ W ∩ proj ⁻¹' tsupport f :=
  closure_minimal (fun _ hy => ⟨mem_of_indicator_ne_zero hy, subset_tsupport f fun h0 => hy
    (indicator_apply_eq_zero.2 fun _ => h0)⟩) (h.isCompact_inter_preimage hc hf).isClosed

theorem hasCompactSupport_indicator_comp_proj : HasCompactSupport (W.indicator (f ∘ proj)) :=
  (h.isCompact_inter_preimage hc hf).of_isClosed_subset (isClosed_tsupport _)
    (h.tsupport_indicator_comp_proj_subset hc hf)

end OrbifoldSpace.IsUniformized

namespace MetricBundle

variable {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V} {f : X → V}

variable [T2Space X] [FiniteDimensional ℝ V] (hf : F.IsSmooth f) (hc : HasCompactSupport f)
  (h : IsUniformized W s) (hs : tsupport f ⊆ proj '' W)
include hf hc h hs

/-- **The smooth section over the manifold.** -/
theorem IsSmooth.indicator_comp_proj : F.cover.IsSmooth (W.indicator (f ∘ proj)) := by
  refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_
  by_cases hy : y ∈ W
  · refine (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hf y).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hy] with z hz using indicator_of_mem hz _
  · exact (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun hy' =>
        hy (h.tsupport_indicator_comp_proj_subset hc hs hy').1)

variable [I.Boundaryless]

/-- The covariant derivative over the manifold. -/
theorem IsSmooth.deriv_indicator_comp_proj (i : Fin n) :
    F.cover.deriv i (W.indicator (f ∘ proj)) = W.indicator (F.deriv i f ∘ proj) := by
  funext y
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy, hf.deriv_comp_proj i]
    refine InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ i
    filter_upwards [h.isOpen.mem_nhds hy] with z hz using indicator_of_mem hz _
  · rw [indicator_of_notMem hy]
    exact InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport i fun hy' =>
      hy (h.tsupport_indicator_comp_proj_subset hc hs hy').1

/-- The covariant derivative over the manifold, as a form. -/
theorem IsSmooth.gradient_indicator_comp_proj :
    F.cover.gradient (W.indicator (f ∘ proj)) = W.indicator (F.gradient f ∘ proj) := by
  funext y
  ext i : 1
  refine (congrFun (hf.deriv_indicator_comp_proj hc h hs i) y).trans ?_
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    rfl

end MetricBundle

namespace MetricFrame

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]
  (T : MetricFrame I X n) (h : IsUniformized W s) {V : Type*} [NormedAddCommGroup V] {g : X → V}
  (hg : AEStronglyMeasurable g T.volume)
include h hg

/-- **Integrals over the set.** -/
theorem setIntegral_comp_proj [NormedSpace ℝ V] :
    ∫ y in W, g (proj y) ∂T.cover.volume = (s.card : ℝ) • ∫ x in proj '' W, g x ∂T.volume := by
  have h1 : AEStronglyMeasurable g ((T.cover.volume.restrict W).map proj) := by
    rw [T.map_restrict_of_isUniformized h]
    exact hg.restrict.smul_measure _
  rw [← integral_map continuous_proj.aemeasurable h1, T.map_restrict_of_isUniformized h,
    integral_smul_measure, ENNReal.toReal_natCast]

/-- **Lebesgue norms over the set.** -/
theorem eLpNorm_indicator_comp_proj (p : ℝ≥0∞) :
    eLpNorm (W.indicator (g ∘ proj)) p T.cover.volume =
      (s.card : ℝ≥0∞) ^ (1 / p).toReal • eLpNorm g p (T.volume.restrict (proj '' W)) := by
  have h1 : AEStronglyMeasurable g ((T.cover.volume.restrict W).map proj) := by
    rw [T.map_restrict_of_isUniformized h]
    exact hg.restrict.smul_measure _
  rw [eLpNorm_indicator_eq_eLpNorm_restrict h.isOpen.measurableSet,
    ← eLpNorm_map_measure h1 continuous_proj.aemeasurable, T.map_restrict_of_isUniformized h]
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · obtain ⟨m, hm, -⟩ := h.surjOn hu ⟨hu, rfl⟩
    exact eLpNorm_smul_measure_of_ne_zero
      (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)) _ _ _

end MetricFrame

/-- **Partitions of unity** by functions with support in the images of uniformised sets. -/
theorem exists_partition_isUniformized [I.Boundaryless] [T2Space X] {K : Set X}
    (hK : IsCompact K) : ∃ (t : Finset X) (W : X → Set (Cover I X)) (s : X → Finset (Move I X))
      (ρ : X → X → ℝ), (∀ i, IsUniformized (W i) (s i)) ∧ (∀ i, IsSmoothFunction I (ρ i)) ∧
        (∀ i, HasCompactSupport (ρ i)) ∧ (∀ i, tsupport (ρ i) ⊆ proj '' W i) ∧
          (∀ i x, 0 ≤ ρ i x) ∧ ∀ x ∈ K, ∑ i ∈ t, ρ i x = 1 := by
  have := locallyCompactSpace_quotient I X
  choose W s hW h using fun x : X => exists_isUniformized (lift x : Cover I X)
  choose U hU hxU hUc using fun x : X => exists_isOpen_mem_isCompact_closure x
  have hW' (x : X) := (h x).inter_preimage (hU x)
  obtain ⟨ρ, hρ, hsub⟩ := exists_smoothPartition I hK.isClosed
    (fun x => proj '' (W x ∩ proj ⁻¹' U x)) (fun x => isOpenMap_proj _ (hW' x).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, lift x, ⟨hW x, by rw [mem_preimage, proj_lift]; exact hxU x⟩,
      proj_lift x⟩
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hK
  refine ⟨hfin.toFinset, _, s, fun i => ρ i, hW', hρ, fun i => (hUc i).of_isClosed_subset
    (isClosed_tsupport _) ((hsub i).trans ?_), hsub, fun i x => ρ.nonneg i x, fun x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact subset_closure hy.2
  · rw [← ρ.sum_eq_one hx]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hfin.mem_toFinset.2 ⟨x, hi, hx⟩

end FurtherProofs.Orbifold
