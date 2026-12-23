/-
The pairs of pants of a marking among the adapted subsurfaces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components

/-!
# The pairs of pants of a marking

The curves of a marking cut the surface into pairs of pants.  The subsurfaces adapted to the
marking, `Surface.Marking.IsAdapted`, are made of some of these pairs of pants; the single pairs of
pants are the adapted subsurfaces that contain no curve of the marking.

## Main results

* `Published2.Links.SurfaceMarking.isPants_iff_isAdapted`
-/

open Set Surface BordismPresentation.Markings
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceMarking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- **The pairs of pants of a marking** in the proofs are the subsurfaces adapted to the marking
that contain none of its curves. -/
theorem isPants_iff_isAdapted (M : Marking X) (P : Set S) :
    IsPants M P ↔ M.IsAdapted P ∧ ∀ c ∈ M.curves, ¬ c ⊆ P := by
  refine ⟨fun h => ⟨⟨M.curves, Subset.rfl, h⟩, fun c hc hcP => ?_⟩, fun ⟨h, hP⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
    exact (mem_region.1 (subset_region h (hcP hx))).2 c hc hx
  · obtain ⟨D, hD, hPD⟩ := h
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hPD).nonempty
    have hsub : P ⊆ region I M.curves := fun y hy => mem_region.2
      ⟨(mem_region.1 (subset_region hPD hy)).1, fun c hc hyc =>
        disjoint_left.1 ((curve_subset_or_disjoint ⟨D, hD, hPD⟩ hc).resolve_left (hP c hc)) hyc hy⟩
    refine ⟨x, hsub hx, Subset.antisymm ?_ ?_⟩
    · exact (isConnected_of_isCutComponent hPD).isPreconnected.subset_connectedComponentIn hx hsub
    · rw [eq_connectedComponentIn_of_mem hPD hx]
      exact connectedComponentIn_mono _ (region_anti hD)

end Published2.Links.SurfaceMarking
