/-
The measure of a set that is known through parametrisations with densities.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density

/-!
# The measure of a parametrised set

A set without any structure that is covered by countably many parametrisations by open sets of a
vector space, with densities that change by the absolute value of the determinant, has a measure for
which they are the densities.

## Main definitions

* `FurtherProofs.InstantonKnot.IsDensityAtlas`: the parametrisations and the densities.
* `FurtherProofs.InstantonKnot.chartSpace`: the measurable sets.

## Main result

* `FurtherProofs.InstantonKnot.IsDensityAtlas.exists_measure`: the measure.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {S ι : Type*} {V : ι → Set E} {φ : ι → E → S} {g : ι → E → ℝ}

/-- Parametrisations of a set by open sets of a vector space, with densities that change by the
absolute value of the determinant. -/
structure IsDensityAtlas (V : ι → Set E) (φ : ι → E → S) (g : ι → E → ℝ) : Prop where
  isOpen (i : ι) : IsOpen (V i)
  injOn (i : ι) : InjOn (φ i) (V i)
  nonneg (i : ι) {s : E} (hs : s ∈ V i) : 0 ≤ g i s
  continuousOn (i : ι) : ContinuousOn (g i) (V i)
  change (i j : ι) {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (h : φ i s = φ j t) :
    ∃ (θ : E → E) (θ' : E →L[ℝ] E), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, θ u ∈ V j ∧ φ j (θ u) = φ i u) ∧ g i s = |θ'.det| * g j t

/-- The sets whose parts in all parametrisations are measurable. -/
@[reducible] def chartSpace (V : ι → Set E) (φ : ι → E → S) (hV : ∀ i, IsOpen (V i)) :
    MeasurableSpace S where
  MeasurableSet' A := ∀ i, MeasurableSet (V i ∩ φ i ⁻¹' A)
  measurableSet_empty := by simp
  measurableSet_compl A hA i := by
    rw [preimage_compl, ← sdiff_eq, ← sdiff_self_inter]
    exact (hV i).measurableSet.diff (hA i)
  measurableSet_iUnion f hf i := by
    rw [preimage_iUnion, inter_iUnion]
    exact .iUnion fun n => hf n i

namespace IsDensityAtlas

omit [MeasurableSpace E] [BorelSpace E] in
/-- The change of parameters is one differentiable map on an open set. -/
theorem exists_change (h : IsDensityAtlas V φ g) (i j : ι) :
    IsOpen (V i ∩ φ i ⁻¹' (φ j '' V j)) ∧ ∃ (Θ : E → E) (L : E → E →L[ℝ] E),
      ∀ s ∈ V i ∩ φ i ⁻¹' (φ j '' V j), Θ s ∈ V j ∧ φ j (Θ s) = φ i s ∧ HasFDerivAt Θ (L s) s ∧
        g i s = |(L s).det| * g j (Θ s) := by
  classical
  set O := V i ∩ φ i ⁻¹' (φ j '' V j)
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨hsV, t, ht, hst⟩ := hs
    obtain ⟨θ, θ', -, -, h3, -⟩ := h.change i j hsV ht hst.symm
    filter_upwards [h3, (h.isOpen i).mem_nhds hsV] with u hu huV
    exact ⟨huV, θ u, hu⟩
  refine ⟨hO, ?_⟩
  have h1 : ∀ s, ∃ t, s ∈ O → t ∈ V j ∧ φ j t = φ i s := fun s => by
    by_cases hs : s ∈ O
    · obtain ⟨-, t, ht⟩ := hs
      exact ⟨t, fun _ => ht⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose Θ hΘ using h1
  have h2 : ∀ s, ∃ L : E →L[ℝ] E, s ∈ O → HasFDerivAt Θ L s ∧ g i s = |L.det| * g j (Θ s) :=
    fun s => by
      by_cases hs : s ∈ O
      · obtain ⟨θ, L, h3, h4, h5, h6⟩ := h.change i j hs.1 (hΘ s hs).1 (hΘ s hs).2.symm
        refine ⟨L, fun _ => ⟨h4.congr_of_eventuallyEq ?_, h6⟩⟩
        filter_upwards [h5, hO.mem_nhds hs] with u hu huO
        exact h.injOn j (hΘ u huO).1 hu.1 ((hΘ u huO).2.trans hu.2.symm)
      · exact ⟨0, fun h => absurd h hs⟩
  choose L hL using h2
  exact ⟨Θ, L, fun s hs => ⟨(hΘ s hs).1, (hΘ s hs).2, hL s hs⟩⟩

/-- Images of measurable sets are measurable. -/
theorem measurableSet_image (h : IsDensityAtlas V φ g) {i : ι} {A : Set E} (hA : MeasurableSet A)
    (hAV : A ⊆ V i) : MeasurableSet[chartSpace V φ h.isOpen] (φ i '' A) := fun j => by
  obtain ⟨hO, Θ, L, hΘ⟩ := h.exists_change j i
  set O := V j ∩ φ j ⁻¹' (φ i '' V i)
  have h1 : V j ∩ φ j ⁻¹' (φ i '' A) = O ∩ Θ ⁻¹' A := by
    ext s
    constructor
    · rintro ⟨hs, t, ht, hst⟩
      have hsO : s ∈ O := ⟨hs, t, hAV ht, hst⟩
      refine ⟨hsO, ?_⟩
      rwa [mem_preimage, h.injOn i (hΘ s hsO).1 (hAV ht) ((hΘ s hsO).2.1.trans hst.symm)]
    · exact fun ⟨hs, hs'⟩ => ⟨hs.1, Θ s, hs', (hΘ s hs).2.1⟩
  have h2 : ContinuousOn Θ O := fun s hs => (hΘ s hs).2.2.1.continuousAt.continuousWithinAt
  rw [h1, ← Subtype.image_preimage_coe]
  exact hO.measurableSet.subtype_image
    ((continuousOn_iff_continuous_domRestrict.1 h2).measurable hA)

variable [FiniteDimensional ℝ E]

/-- **The measure of a parametrised set with densities.** -/
theorem exists_measure (h : IsDensityAtlas V φ g) (ν : Measure E) [ν.IsAddHaarMeasure] {C : Set ι}
    (hC : C.Countable) (hcov : ∀ x, ∃ i ∈ C, ∃ s ∈ V i, φ i s = x) :
    ∃ μ : @Measure S (chartSpace V φ h.isOpen), @SFinite S (chartSpace V φ h.isOpen) μ ∧
      ∀ i, @IsDensityChart E S _ (chartSpace V φ h.isOpen) μ ν (V i) (φ i) (g i) := by
  classical
  let _ := chartSpace V φ h.isOpen
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, inferInstance, fun i => ?_⟩
    obtain ⟨j, hj, -⟩ := hcov (φ i 0)
    exact absurd hj (notMem_empty j)
  obtain ⟨c, rfl⟩ := hC.exists_eq_range hne
  simp only [mem_range, exists_exists_eq_and] at hcov
  -- the points that do not come earlier
  let K (n : ℕ) : Set E := V (c n) \ ⋃ m ∈ Iio n, V (c n) ∩ φ (c n) ⁻¹' (φ (c m) '' V (c m))
  have hK (n : ℕ) : MeasurableSet (K n) := (h.isOpen _).measurableSet.diff
    (.biUnion (to_countable _) fun m _ => (h.exists_change (c n) (c m)).1.measurableSet)
  have hKV (n : ℕ) : K n ⊆ V (c n) := sdiff_subset
  have hcov' (x : S) : ∃ n, ∃ s ∈ K n, φ (c n) s = x := by
    obtain ⟨s, hs, hsx⟩ := Nat.find_spec (hcov x)
    refine ⟨_, s, ⟨hs, fun h1 => ?_⟩, hsx⟩
    obtain ⟨m, hm, -, t, ht, hts⟩ := mem_iUnion₂.1 h1
    exact Nat.find_min (hcov x) hm ⟨t, ht, hts.trans hsx⟩
  have hdisj {m n : ℕ} {s t : E} (hs : s ∈ K m) (ht : t ∈ K n) (hst : φ (c m) s = φ (c n) t) :
      m = n := by
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact (ht.2 (mem_biUnion hmn ⟨hKV n ht, s, hKV m hs, hst⟩)).elim
    · exact hmn
    · exact (hs.2 (mem_biUnion hmn ⟨hKV m hs, t, hKV n ht, hst.symm⟩)).elim
  -- the images of the measures with densities
  let ψ (n : ℕ) : E → S := (K n).piecewise (φ (c n)) fun _ => φ (c n) 0
  have hψ (n : ℕ) : Measurable (ψ n) := fun B hB => by
    have h1 : φ (c n) ⁻¹' B ∩ K n = V (c n) ∩ φ (c n) ⁻¹' B ∩ K n := by
      rw [inter_right_comm, inter_eq_right.2 (hKV n), inter_comm]
    rw [piecewise_preimage, Set.ite, h1]
    exact ((hB (c n)).inter (hK n)).union ((measurable_const hB).diff (hK n))
  let μ : Measure S := .sum fun n =>
    ((ν.restrict (K n)).withDensity fun s => ENNReal.ofReal (g (c n) s)).map (ψ n)
  have hμ {B : Set S} (hB : MeasurableSet B) :
      μ B = ∑' n, ∫⁻ s in K n ∩ φ (c n) ⁻¹' B, ENNReal.ofReal (g (c n) s) ∂ν := by
    rw [Measure.sum_apply _ hB]
    refine tsum_congr fun n => ?_
    rw [Measure.map_apply (hψ n) hB, withDensity_apply _ (hψ n hB),
      Measure.restrict_restrict (hψ n hB)]
    congr 2
    ext s
    rw [inter_comm]
    refine and_congr_right fun h1 => ?_
    rw [mem_preimage, mem_preimage, show ψ n s = φ (c n) s from piecewise_eq_of_mem _ _ _ h1]
  refine ⟨μ, inferInstance, fun i => ⟨(h.isOpen i).measurableSet, ⟨?_, ?_, ?_⟩, h.nonneg i,
    (h.continuousOn i).aemeasurable (h.isOpen i).measurableSet, fun {A} hA hAV => ?_⟩⟩
  · exact injOn_iff_injective.1 (h.injOn i)
  · exact fun B hB => ⟨_, hB i, by ext; simp⟩
  · intro A hA
    rw [domRestrict_eq, image_comp]
    exact h.measurableSet_image ((h.isOpen i).measurableSet.subtype_image hA)
      (Subtype.coe_image_subset _ _)
  · let D (n : ℕ) : Set E := A ∩ φ i ⁻¹' (φ (c n) '' K n)
    have hD (n : ℕ) : MeasurableSet (D n) := by
      have h1 := hA.inter (h.measurableSet_image (hK n) (hKV n) i)
      rwa [← inter_assoc, inter_eq_left.2 hAV] at h1
    have hDA : ⋃ n, D n = A := by
      rw [← inter_iUnion, inter_eq_left]
      exact fun s _ => mem_iUnion.2 (hcov' (φ i s))
    have hDd : Pairwise (Function.onFun Disjoint D) := fun m n hmn => disjoint_left.2 <| by
      rintro s ⟨-, t, ht, hts⟩ ⟨-, u, hu, hus⟩
      exact hmn (hdisj ht hu (hts.trans hus.symm))
    have hsum := lintegral_iUnion hD hDd (fun s => ENNReal.ofReal (g i s)) (μ := ν)
    rw [hDA] at hsum
    rw [hμ (h.measurableSet_image hA hAV), hsum]
    refine tsum_congr fun n => ?_
    obtain ⟨-, Θ, L, hΘ⟩ := h.exists_change i (c n)
    have hDO : D n ⊆ V i ∩ φ i ⁻¹' (φ (c n) '' V (c n)) :=
      fun s hs => ⟨hAV hs.1, image_mono (hKV n) hs.2⟩
    have himg : K n ∩ φ (c n) ⁻¹' (φ i '' A) = Θ '' D n := by
      ext t
      constructor
      · rintro ⟨ht, s, hs, hst⟩
        have h1 : s ∈ D n := ⟨hs, t, ht, hst.symm⟩
        have h2 := hΘ s (hDO h1)
        exact ⟨s, h1, h.injOn _ h2.1 (hKV n ht) (h2.2.1.trans hst)⟩
      · rintro ⟨s, hs, rfl⟩
        have h2 := hΘ s (hDO hs)
        refine ⟨?_, s, hs.1, h2.2.1.symm⟩
        obtain ⟨-, t, ht, hts⟩ := hs
        rwa [h.injOn _ h2.1 (hKV n ht) (h2.2.1.trans hts.symm)]
    have hinj : InjOn Θ (D n) := fun s hs t ht hst => h.injOn i (hDO hs).1 (hDO ht).1 <| by
      rw [← (hΘ s (hDO hs)).2.1, ← (hΘ t (hDO ht)).2.1, hst]
    rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul ν (hD n)
      (fun s hs => (hΘ s (hDO hs)).2.2.1.hasFDerivWithinAt) hinj]
    refine setLIntegral_congr_fun (hD n) fun s hs => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← (hΘ s (hDO hs)).2.2.2]

end IsDensityAtlas

end FurtherProofs.InstantonKnot
