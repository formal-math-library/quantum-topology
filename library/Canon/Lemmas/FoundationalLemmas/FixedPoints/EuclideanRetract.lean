/-
Compact topological manifolds are Euclidean neighbourhood retracts.
-/
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Topology.CWComplex.Classical.Neighborhood

/-!
# Compact manifolds are Euclidean neighbourhood retracts

A compact Hausdorff space in which every point has a chart to some `ℝ^d` embeds in a Euclidean
space with image a retract of an open set. Compact Lie groups are examples.

The embedding is that of the retraction onto a grid complex, and the retraction of an open
neighbourhood comes from Hanner's theorem for the finitely many chart domains.

## Main results

* `FoundationalLemmas.FixedPoints.isEuclideanNeighborhoodRetract_of_chartedSpace`
* `FoundationalLemmas.FixedPoints.isEuclideanNeighborhoodRetract_of_exists_chart`
-/

open Set Topology

noncomputable section

universe v

namespace FoundationalLemmas.FixedPoints

/-- A compact Hausdorff space charted on `ℝ^d` is a Euclidean neighbourhood retract. -/
theorem isEuclideanNeighborhoodRetract_of_chartedSpace (M : Type v) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    IsEuclideanNeighborhoodRetract M := by
  classical
  obtain ⟨N, K, -, e, r, hr⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean M d
  let i : M → EuclideanSpace ℝ (Fin N) := fun m => WithLp.toLp 2 (e m : Fin N → ℝ)
  have hi : Continuous i :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.comp e.continuous)
  have hinj : Function.Injective i := fun m m' h => by
    have h' : e m = e m' := Subtype.ext (congrArg WithLp.ofLp h)
    rw [← hr m, h', hr m']
  have hemb : IsClosedEmbedding i := hi.isClosedEmbedding hinj
  refine ⟨N, i, hemb.isEmbedding, ?_⟩
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have hrange : range i = ∅ := range_eq_empty i
    exact ⟨∅, isOpen_empty, hrange.subset, id, continuousOn_empty _, mapsTo_empty _ _,
      fun x _ => rfl⟩
  | inr hM =>
    have hcont : ContinuousOn (Function.invFun i) (range i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hemb.isEmbedding.toHomeomorph.symm.continuous.congr fun y => ?_
      obtain ⟨m, rfl⟩ := hemb.isEmbedding.toHomeomorph.surjective y
      rw [Homeomorph.symm_apply_apply]
      exact (Function.leftInverse_invFun hinj m).symm
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : M => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
      (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source)
      fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
    obtain ⟨U, g, hU, hrU, -, hg, -, hgi⟩ :=
      HomotopyFinite.hasNeighbourhoodExtension_biUnion (E := EuclideanSpace ℝ (Fin N)) t
        (fun x : M => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
        (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source)
        (fun x => HomotopyFinite.hasNeighbourhoodExtension_source _)
        univ isOpen_univ ht univ (range i) (Function.invFun i) isOpen_univ hemb.isClosed_range
        (hcont.mono inter_subset_left) (mapsTo_univ _ _)
    rw [inter_univ] at hrU hgi
    refine ⟨U, hU, hrU, i ∘ g, hi.comp_continuousOn hg, fun x _ => mem_range_self _, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact congrArg i ((hgi ⟨m, rfl⟩).trans (Function.leftInverse_invFun hinj m))

/-- A compact Hausdorff space in which every point lies in an open set homeomorphic to an open
set of `ℝ^d` is a Euclidean neighbourhood retract. -/
theorem isEuclideanNeighborhoodRetract_of_exists_chart (M : Type v) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (d : ℕ)
    (h : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)), x ∈ φ.source) :
    IsEuclideanNeighborhoodRetract M := by
  choose φ hφ using h
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M :=
    { atlas := range φ
      chartAt := φ
      mem_chart_source := hφ
      chart_mem_atlas := mem_range_self }
  exact isEuclideanNeighborhoodRetract_of_chartedSpace M d

end FoundationalLemmas.FixedPoints
