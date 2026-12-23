/-
Markings without cuts as preimages of the standard graph.
-/
import Canon.Surface.GraphMarking.Witnesses.WithoutCuts

/-!
# Markings without cuts as preimages of the standard graph

Bakalov and Kirillov define markings without cuts first, by homeomorphisms to the standard spheres
with holes, and ask of a marking with cuts that it gives one of them in each piece. The markings of
`FurtherTheory.Marking` are defined in one step. Those with no cut are the ones of the source.

## Main result

* `FurtherTheory.Marking.exists_withoutCuts_iff`: the comparison.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Markings without cuts.** A graph `m` with the distinguished edges `d` is a marking with no cut
of a compact connected surface with boundary exactly if a homeomorphism `ψ` from a standard sphere
with holes, which preserves the orientation and the marked points, takes the standard graph and its
distinguished edge to them. Then the surface has genus zero. -/
theorem exists_withoutCuts_iff {X : ESurface I S} {g n : ℕ} (hS : IsOfType S g n 0) (hn : n ≠ 0)
    {m d : Set (Set S)} :
    (∃ M : Marking X, M.curves = ∅ ∧ M.edges = m ∧ M.distinguished = d) ↔
      g = 0 ∧ ∃ (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) (ψ : ℂ → S), IsStandardGraph R a G D ∧
        (ContinuousOn ψ (holedDisc R a) ∧ BijOn ψ (holedDisc R a) univ ∧
          (∀ z ∈ openHoledDisc R a, PreservesOrientationAt X.orientation ψ z) ∧
          MapsTo ψ (vertices R a) X.markedPoints) ∧
        m = image ψ '' G ∧ d = image ψ '' D := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, h, rfl, rfl⟩
    obtain ⟨R, a, G, D, ψ, hG, hc, hb, ho, hv, he⟩ := M.exists_homeomorph hS hn h
    exact ⟨M.genus_eq_zero hS h, R, a, G, D, ψ, hG, ⟨hc, hb, ho, hv⟩, he⟩
  · rintro ⟨-, R, a, G, D, ψ, hG, ⟨hc, hb, ho, hv⟩, rfl, rfl⟩
    exact exists_of_homeomorph hG hc hb ho hv

end FurtherTheory.Marking
