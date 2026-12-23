/-
A disjoint union of closed discs as a Riemann surface with boundary.
-/
import Canon.Lemmas.RiemannSurface.CayleyDisc

/-!
# Families of discs

The disjoint union of copies of the closed unit disc indexed by a type is a Riemann surface with
boundary, compact for finitely many copies; its charts are the two Cayley transforms on each copy
and its connected components are the copies.

## Main definitions

* `FloerTheory.BorderedNice.DiscFamily`: the disjoint union.
* `FloerTheory.BorderedNice.DiscFamily.mk`: the copies.

## Main results

* `FloerTheory.BorderedNice.DiscFamily.mem_boundary_iff`: the boundary.
* `FloerTheory.BorderedNice.DiscFamily.connectedComponent_mk`: the components.
-/

open Set Filter Topology Canon.Models
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

/-- The disjoint union of copies of the closed disc indexed by `ι`. -/
def DiscFamily (ι : Type) : Type :=
  Σ _ : ι, CayleyDisc.Surface

namespace DiscFamily

variable {ι : Type}

/-- The copy with the index `i`. -/
def mk (i : ι) (q : CayleyDisc.Surface) : DiscFamily ι :=
  ⟨i, q⟩

/-- Every point is in a copy. -/
theorem exists_mk_eq (p : DiscFamily ι) : ∃ i q, mk i q = p :=
  ⟨p.1, p.2, rfl⟩

/-- The copies are disjoint. -/
theorem mk_eq_mk {i j : ι} {q r : CayleyDisc.Surface} : mk i q = mk j r ↔ i = j ∧ q = r := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  cases h
  exact ⟨rfl, rfl⟩

/-- Each copy is embedded. -/
theorem mk_injective (i : ι) : Function.Injective (mk i) :=
  fun _ _ h => (mk_eq_mk.1 h).2

instance : TopologicalSpace (DiscFamily ι) :=
  inferInstanceAs (TopologicalSpace (Σ _ : ι, CayleyDisc.Surface))

instance : T2Space (DiscFamily ι) :=
  inferInstanceAs (T2Space (Σ _ : ι, CayleyDisc.Surface))

instance [Finite ι] : CompactSpace (DiscFamily ι) :=
  inferInstanceAs (CompactSpace (Σ _ : ι, CayleyDisc.Surface))

/-- A copy is open and closed and carries the topology of the disc. -/
theorem isOpenEmbedding_mk (i : ι) : IsOpenEmbedding (mk i) :=
  IsOpenEmbedding.sigmaMk (σ := fun _ : ι => CayleyDisc.Surface)

/-- The range of a copy is closed. -/
theorem isClosed_range_mk (i : ι) : IsClosed (range (mk i)) :=
  (IsClosedEmbedding.sigmaMk (σ := fun _ : ι => CayleyDisc.Surface) (i := i)).isClosed_range

/-- A map is continuous when it is on every copy. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : DiscFamily ι → Y} :
    Continuous f ↔ ∀ i, Continuous (f ∘ mk i) :=
  continuous_sigma_iff

/-- A map is continuous on a set when it is on the set in every copy. -/
theorem continuousOn_of_forall {Y : Type*} [TopologicalSpace Y] {f : DiscFamily ι → Y}
    {s : Set (DiscFamily ι)} (h : ∀ i, ContinuousOn (f ∘ mk i) (mk i ⁻¹' s)) :
    ContinuousOn f s := by
  intro p hp
  obtain ⟨i, q, rfl⟩ := exists_mk_eq p
  have hq := h i q hp
  rw [ContinuousWithinAt] at hq ⊢
  rw [nhdsWithin, ← (isOpenEmbedding_mk i).map_nhds_eq q, inf_comm]
  rw [← Filter.push_pull', comap_principal, inf_comm, ← nhdsWithin, tendsto_map'_iff]
  exact hq

/-- The punctured neighbourhoods are those of the disc. -/
theorem map_nhdsNE (i : ι) (q : CayleyDisc.Surface) :
    Filter.map (mk i) (𝓝[≠] q) = 𝓝[≠] mk i q := by
  have h := (isOpenEmbedding_mk i).isInducing.map_nhdsWithin_eq {q}ᶜ q
  rw [h]
  refine le_antisymm (nhdsWithin_mono _ ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact fun e => hr (mk_injective i e)
  · refine nhdsWithin_le_iff.2 ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpenEmbedding_mk i).isOpen_range.mem_nhds
      (mem_range_self q)), eventually_mem_nhdsWithin] with p ⟨r, hr⟩ hp
    exact ⟨r, fun e => hp (hr ▸ e ▸ rfl), hr⟩

instance : ChartedSpace (EuclideanHalfSpace 2) (DiscFamily ι) where
  atlas := range fun p : ι × Bool =>
    (CayleyDisc.chart p.2).lift_openEmbedding (isOpenEmbedding_mk p.1)
  chartAt p := (chartAt (EuclideanHalfSpace 2) p.2).lift_openEmbedding (isOpenEmbedding_mk p.1)
  mem_chart_source p := ⟨p.2, mem_chart_source _ p.2, rfl⟩
  chart_mem_atlas p := by
    obtain ⟨b, hb⟩ := chart_mem_atlas (EuclideanHalfSpace 2) p.2
    exact ⟨(p.1, b), by rw [← hb]⟩

/-- A chart of a copy. -/
theorem exists_chart {e : OpenPartialHomeomorph (DiscFamily ι) (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) (DiscFamily ι)) :
    ∃ i b, e = (CayleyDisc.chart b).lift_openEmbedding (isOpenEmbedding_mk i) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := he
  exact ⟨i, b, rfl⟩

/-- Charts of different copies do not overlap. -/
theorem trans_source_eq_empty {i j : ι} (hij : i ≠ j) (b c : Bool) :
    (((CayleyDisc.chart b).lift_openEmbedding (isOpenEmbedding_mk i)).symm ≫ₕ
      (CayleyDisc.chart c).lift_openEmbedding (isOpenEmbedding_mk j)).source = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨-, r, -, hr⟩
  exact hij (mk_eq_mk.1 hr).1.symm

instance : IsManifold (𝓡∂ 2) ∞ (DiscFamily ι) where
  compatible {e e'} he he' := by
    obtain ⟨i, b, rfl⟩ := exists_chart he
    obtain ⟨j, c, rfl⟩ := exists_chart he'
    by_cases hij : i = j
    · subst hij
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡∂ 2)) (mem_range_self b)
        (mem_range_self c)
    · exact ContDiffGroupoid.mem_of_source_eq_empty _ (trans_source_eq_empty hij b c)

open BorderedRiemannSurface in
instance : BorderedRiemannSurface (DiscFamily ι) where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    intro e he e' he'
    obtain ⟨i, b, rfl⟩ := exists_chart he
    obtain ⟨j, c, rfl⟩ := exists_chart he'
    by_cases hij : i = j
    · subst hij
      have h := BorderedRiemannSurface.isHolomorphicInside (X := CayleyDisc.Surface)
        (CayleyDisc.chart b) (mem_range_self b) (CayleyDisc.chart c) (mem_range_self c)
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      refine DifferentiableOn.congr h fun z _ => ?_
      simp [(isOpenEmbedding_mk i).injective.extend_apply]
    · rw [trans_source_eq_empty hij b c]
      exact fun z hz => hz.2.elim

/-- The boundary of each copy is its circle. -/
theorem mem_boundary_iff (i : ι) (q : CayleyDisc.Surface) :
    mk i q ∈ (𝓡∂ 2).boundary (DiscFamily ι) ↔ ‖CayleyDisc.val q‖ = 1 := by
  rw [← CayleyDisc.mem_boundary_iff]
  show (𝓡∂ 2).IsBoundaryPoint _ ↔ (𝓡∂ 2).IsBoundaryPoint _
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  have e : extChartAt (𝓡∂ 2) (mk i q) (mk i q) = extChartAt (𝓡∂ 2) q q := by
    show (𝓡∂ 2) (((chartAt (EuclideanHalfSpace 2) q).lift_openEmbedding (isOpenEmbedding_mk i))
      (mk i q)) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  rw [e]

/-- The components are the copies. -/
theorem connectedComponent_mk (i : ι) (q : CayleyDisc.Surface) :
    connectedComponent (mk i q) = range (mk i) :=
  Subset.antisymm
    (IsClopen.connectedComponent_subset ⟨isClosed_range_mk i, (isOpenEmbedding_mk i).isOpen_range⟩
      (mem_range_self q))
    ((isConnected_range (isOpenEmbedding_mk i).continuous).subset_connectedComponent
      (mem_range_self q))

end DiscFamily

end FloerTheory.BorderedNice
