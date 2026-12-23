/-
Covers of a compact bifold by compact parts of some of its charts.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Extension
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CompactCovers

/-!
# Covers by parts of some charts

If some charts of a compact bifold cover it, then so do finitely many compact parts of them.  These
parts are a cover both for the atlas of these charts and for the atlas of all charts.

## Main result

* `InstantonWeb.exists_compactCovers_part`: the cover.
-/

open scoped Manifold
open Set InstantonFloer.Admissible

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {ι : Type} {κ : ι → A.Index}

/-- **A cover for some charts and for all charts.** -/
theorem exists_compactCovers_part (hκ : A.Covers κ) (hi : κ.Injective) :
    ∃ C ∈ compactCovers (A.part hκ), ∃ D : A.Index → Set (Coord 3),
      (C.1.map ⟨κ, hi⟩, D) ∈ compactCovers A ∧ ∀ j, D (κ j) = C.2 j := by
  obtain ⟨C, hC⟩ := (compactCovers_nonempty_iff (A.part hκ)).2 ‹_›
  have hD (j : ι) := hi.extend_apply C.2 (fun _ => ∅) j
  refine ⟨C, hC, Function.extend κ C.2 fun _ => ∅, ⟨fun i h => ?_, fun p => ?_⟩, hD⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    exact (congrArg (fun K => IsCompact K ∧ K ⊆ A.domain (κ j)) (hD j)).mpr (hC.1 j hj)
  · obtain ⟨j, hj, x, hx, e⟩ := hC.2 p
    exact ⟨κ j, Finset.mem_map_of_mem _ hj, x, (congrArg (x ∈ ·) (hD j)).mpr hx, e⟩

end InstantonWeb
