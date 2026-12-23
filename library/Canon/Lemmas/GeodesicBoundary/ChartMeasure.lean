/-
Measures on a space that its charts carry to a given measure.
-/
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Measures glued from charts

Let `A` be a set of charts of a space `M` in a space `X` with a measure `ν`, such that near each
point the changes of charts preserve `ν`.  Then there is exactly one Borel measure on `M` that each
chart carries to `ν`.

* `ComparisonTheorems.GeodesicVolume.exists_chartMeasure`: there is such a measure.
* `ComparisonTheorems.GeodesicVolume.chartMeasure_ext`: there is at most one.
* `ComparisonTheorems.GeodesicVolume.map_restrict_eq_iff`: the same condition as an equality of measures.
* `ComparisonTheorems.GeodesicVolume.measure_image_eq_of_injOn`: a map to `M` that preserves the measure
  near each point preserves the measure of each measurable set on which it is injective.
-/

open Set MeasureTheory Topology Filter

namespace ComparisonTheorems.GeodesicVolume

/-- Let `p` map a space `D` to `M` so that near each point it carries measurable sets to measurable
sets of the same measure.  Then a measurable set on which `p` is injective has the measure of its
image. -/
theorem measure_image_eq_of_injOn {M D : Type*} [MeasurableSpace M] [TopologicalSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D] {μ : Measure M} {ν : Measure D}
    {p : D → M}
    (hp : ∀ x, ∃ u ∈ 𝓝 x, ∀ s ⊆ u, MeasurableSet s → MeasurableSet (p '' s) ∧ μ (p '' s) = ν s)
    {F : Set D} (hF : MeasurableSet F) (hinj : InjOn p F) : μ (p '' F) = ν F := by
  choose u hu hus using hp
  rcases isEmpty_or_nonempty D with hD | hD
  · rw [eq_empty_of_isEmpty F, image_empty, measure_empty, measure_empty]
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x => interior (u x)) fun x => interior_mem_nhds.2 (hu x)
  obtain ⟨e, rfl⟩ := hcc.exists_eq_range (by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp only [biUnion_empty] at hcov
    exact empty_ne_univ hcov)
  simp only [biUnion_range] at hcov
  set U : ℕ → Set D := fun n => interior (u (e n))
  have hU : ∀ n, MeasurableSet (F ∩ disjointed U n) :=
    fun n => hF.inter (MeasurableSet.disjointed (fun k => isOpen_interior.measurableSet) n)
  have hsub : ∀ n, F ∩ disjointed U n ⊆ u (e n) :=
    fun n => inter_subset_right.trans ((disjointed_subset U n).trans interior_subset)
  have hFU : ⋃ n, F ∩ disjointed U n = F := by
    rw [← inter_iUnion, iUnion_disjointed, hcov, inter_univ]
  have hdisj : Pairwise fun m n => Disjoint (F ∩ disjointed U m) (F ∩ disjointed U n) :=
    fun m n hmn => (disjoint_disjointed U hmn).mono inter_subset_right inter_subset_right
  have hdisj' : Pairwise fun m n =>
      Disjoint (p '' (F ∩ disjointed U m)) (p '' (F ∩ disjointed U n)) := fun m n hmn => by
    simp only [disjoint_iff_inter_eq_empty]
    rw [← hinj.image_inter inter_subset_left inter_subset_left, (hdisj hmn).inter_eq, image_empty]
  have himg : ⋃ n, p '' (F ∩ disjointed U n) = p '' F := by
    rw [← image_iUnion, hFU]
  rw [← himg, measure_iUnion hdisj' fun n => (hus _ _ (hsub n) (hU n)).1]
  conv_rhs => rw [← hFU, measure_iUnion hdisj hU]
  exact tsum_congr fun n => (hus _ _ (hsub n) (hU n)).2

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The image of a set under a chart, as a preimage under the inverse chart. -/
theorem image_eq_target_inter {φ : PartialHomeomorph M X} {s : Set M} (hs : s ⊆ φ.source) :
    φ '' s = φ.target ∩ φ.symm ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ.map_source (hs hx), by rwa [mem_preimage, φ.left_inv (hs hx)]⟩
  · rintro ⟨hy, hys⟩
    exact ⟨φ.symm y, hys, φ.right_inv hy⟩

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace X]

/-- Two measures on a second countable space that agree on the small measurable subsets of a
measurable set agree on this set. -/
theorem measure_eq_of_locally [SecondCountableTopology M] {μ μ' : Measure M} {s : Set M}
    (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, ∀ t ⊆ u ∩ s, MeasurableSet t → μ t = μ' t) : μ s = μ' s := by
  choose! u hu hut using h
  obtain ⟨c, hcs, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => interior (u x)) (s := s) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hu x hx))
  have := hc.to_subtype
  have hres : μ.restrict (⋃ x : c, interior (u x) ∩ s) =
      μ'.restrict (⋃ x : c, interior (u x) ∩ s) := by
    rw [Measure.restrict_iUnion_congr]
    rintro ⟨x, hx⟩
    have hm : MeasurableSet (interior (u x) ∩ s) := isOpen_interior.measurableSet.inter hs
    ext t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact hut x (hcs hx) _ (inter_subset_right.trans (inter_subset_inter_left _ interior_subset))
      (ht.inter hm)
  have hsub : (⋃ x : c, interior (u x) ∩ s) = s := by
    refine Subset.antisymm (iUnion_subset fun x => inter_subset_right) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy, hx⟩
  rw [hsub] at hres
  have := congrArg (fun m : Measure M => m s) hres
  simpa only [Measure.restrict_apply_self] using this

variable {ν : Measure X} {A : Set (PartialHomeomorph M X)}

/-- There is at most one measure that the charts carry to a given measure. -/
theorem chartMeasure_ext [SecondCountableTopology M] (ho : ∀ φ ∈ A, IsOpen φ.source)
    (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source) {μ μ' : Measure M}
    (h : ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ s = ν (φ '' s))
    (h' : ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ' s = ν (φ '' s)) : μ = μ' := by
  ext s hs
  refine measure_eq_of_locally hs fun x _ => ?_
  obtain ⟨φ, hφ, hx⟩ := hc x
  exact ⟨φ.source, (ho φ hφ).mem_nhds hx, fun t ht htm => by
    rw [h φ hφ t (ht.trans inter_subset_left) htm, h' φ hφ t (ht.trans inter_subset_left) htm]⟩

variable [BorelSpace X]

/-- A chart with measurable image carries measurable sets to measurable sets. -/
theorem measurableSet_image {φ : PartialHomeomorph M X} (ht : MeasurableSet φ.target) {s : Set M}
    (hs : s ⊆ φ.source) (hsm : MeasurableSet s) : MeasurableSet (φ '' s) := by
  rw [image_eq_target_inter hs, ← Subtype.image_preimage_coe]
  exact ht.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 φ.continuousOn_symm).measurable hsm)

/-- The measure that a chart brings from its image. -/
theorem map_symm_apply {φ : PartialHomeomorph M X} (ht : MeasurableSet φ.target) {s : Set M}
    (hs : s ⊆ φ.source) (hsm : MeasurableSet s) :
    (ν.restrict φ.target).map φ.symm s = ν (φ '' s) := by
  have hm : AEMeasurable φ.symm (ν.restrict φ.target) := φ.continuousOn_symm.aemeasurable ht
  rw [Measure.map_apply_of_aemeasurable hm hsm, image_eq_target_inter hs, inter_comm,
    Measure.restrict_apply' ht]

/-- A chart with measurable image carries a measure to `ν` exactly when it does so on each
measurable subset of its domain. -/
theorem map_restrict_eq_iff {φ : PartialHomeomorph M X} (hs : MeasurableSet φ.source)
    (ht : MeasurableSet φ.target) {μ : Measure M} :
    (μ.restrict φ.source).map φ = ν.restrict φ.target ↔
      ∀ s ⊆ φ.source, MeasurableSet s → μ s = ν (φ '' s) := by
  have hm : AEMeasurable φ (μ.restrict φ.source) := φ.continuousOn.aemeasurable hs
  constructor
  · intro h s hsφ hsm
    have himg := measurableSet_image ht hsφ hsm
    have h1 : (μ.restrict φ.source).map φ (φ '' s) = ν.restrict φ.target (φ '' s) := by rw [h]
    rw [Measure.map_apply_of_aemeasurable hm himg, Measure.restrict_apply' hs,
      Measure.restrict_apply' ht,
      inter_eq_left.2 ((image_mono hsφ).trans φ.image_source_subset)] at h1
    rw [← h1]
    congr 1
    ext x
    constructor
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hsφ hx⟩
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      rwa [← φ.injOn (hsφ hy) hx hyx]
  · intro h
    ext t ht'
    rw [Measure.map_apply_of_aemeasurable hm ht', Measure.restrict_apply' hs,
      Measure.restrict_apply' ht]
    have h0 : MeasurableSet (φ ⁻¹' t ∩ φ.source) := by
      rw [inter_comm, ← Subtype.image_preimage_coe]
      exact hs.subtype_image
        ((continuousOn_iff_continuous_domRestrict.1 φ.continuousOn).measurable ht')
    rw [h _ inter_subset_right h0]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact ⟨hx, φ.map_source hxs⟩
    · rintro ⟨hy, hyt⟩
      exact ⟨φ.symm y, ⟨by rwa [mem_preimage, φ.right_inv hyt], φ.map_target hyt⟩, φ.right_inv hyt⟩

/-- **Charts whose changes preserve a measure glue it**: if near each common point of two charts
the second is the first followed by a map that preserves `ν`, some measure on the space is carried
to `ν` by each chart. -/
theorem exists_chartMeasure [SecondCountableTopology M] (ho : ∀ φ ∈ A, IsOpen φ.source)
    (ht : ∀ φ ∈ A, MeasurableSet φ.target) (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source)
    (htr : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : X → X, (∀ s, ν (g '' s) = ν s) ∧ ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃ μ : Measure M, ∀ φ ∈ A, ∀ s ⊆ φ.source, MeasurableSet s → μ s = ν (φ '' s) := by
  -- two charts bring the same measure to the common part of their domains
  have hagree : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ s ⊆ φ.source ∩ ψ.source, MeasurableSet s →
      (ν.restrict φ.target).map φ.symm s = (ν.restrict ψ.target).map ψ.symm s := by
    intro φ hφ ψ hψ s hs hsm
    refine measure_eq_of_locally hsm fun x hx => ?_
    obtain ⟨g, hg, hev⟩ := htr φ hφ ψ hψ x (hs hx)
    refine ⟨_, hev, fun t ht' htm => ?_⟩
    have htφ : t ⊆ φ.source := fun y hy => (hs (ht' hy).2).1
    have htψ : t ⊆ ψ.source := fun y hy => (hs (ht' hy).2).2
    rw [map_symm_apply (ht φ hφ) htφ htm, map_symm_apply (ht ψ hψ) htψ htm, ← hg, image_image]
    exact congrArg ν (image_congr fun y hy => ((ht' hy).1 : ψ y = g (φ y)).symm)
  choose φ hφ hxφ using hc
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun ψ _ s _ _ => by simp [eq_empty_of_isEmpty s]⟩
  obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x => (φ x).source) fun x => (ho _ (hφ x)).mem_nhds (hxφ x)
  obtain ⟨e, rfl⟩ := hcc.exists_eq_range (by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp only [biUnion_empty] at hcov
    exact empty_ne_univ hcov)
  simp only [biUnion_range] at hcov
  set U : ℕ → Set M := fun n => (φ (e n)).source
  have hU : ∀ n, MeasurableSet (disjointed U n) :=
    fun n => MeasurableSet.disjointed (fun k => (ho _ (hφ (e k))).measurableSet) n
  refine ⟨Measure.sum fun n =>
    ((ν.restrict (φ (e n)).target).map (φ (e n)).symm).restrict (disjointed U n),
    fun ψ hψ s hs hsm => ?_⟩
  rw [Measure.sum_apply _ hsm]
  have h1 : ∀ n, ((ν.restrict (φ (e n)).target).map (φ (e n)).symm).restrict (disjointed U n) s =
      (ν.restrict ψ.target).map ψ.symm (s ∩ disjointed U n) := fun n => by
    rw [Measure.restrict_apply hsm]
    exact hagree _ (hφ _) ψ hψ _ (fun x hx => ⟨disjointed_subset U n hx.2, hs hx.1⟩)
      (hsm.inter (hU n))
  simp only [h1]
  rw [← measure_iUnion (fun m n hmn => (disjoint_disjointed U hmn).mono inter_subset_right
    inter_subset_right) fun n => hsm.inter (hU n), ← inter_iUnion, iUnion_disjointed, hcov,
    inter_univ, map_symm_apply (ht ψ hψ) hs hsm]

end ComparisonTheorems.GeodesicVolume
