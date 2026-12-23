/-
Properties that hold near the puncture at every complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Shrunk

/-!
# Properties near the puncture

A property of diagrams holds near the puncture of a diagram when it holds at every diagram matched
to it in all curves whose chart has a disc as closure, met by each arc in a connected set, and
lies in the image of one neighbourhood of the puncture.  One neighbourhood serves all complex
structures, so the property then holds on all small charts of the diagram itself.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.HoldsNearPuncture`: such properties.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.HoldsNearPuncture.exists_radius`: small charts.
-/

open scoped Manifold ContDiff Topology
open Set Metric BorderedFloer FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {W : PointedMatchedCircle 1}

/-- `P` holds near the puncture of `S`: at every diagram matched to `S` in all curves whose chart
has a disc as closure, inside the image of one neighbourhood of the puncture, which each arc meets
in a connected set. -/
def HoldsNearPuncture (P : AnalyticBorderedDiagram W → Prop) (S : AnalyticBorderedDiagram W) :
    Prop :=
  ∃ N ∈ 𝓝 S.puncture, ∀ (H : AnalyticBorderedDiagram W) (e : SurfaceMatch S H),
    e.MatchesAlpha → e.MatchesBeta → e.MatchesArcs →
      closure H.endChart.source ⊆ e.map '' N → (∃ φ, IsDiscEnd H φ) →
        (∀ i, IsPreconnected (range (H.arc i) ∩ closure H.endChart.source)) → P H

/-- **Small charts.**  A property that holds near the puncture holds on all small charts. -/
theorem HoldsNearPuncture.exists_radius {P : AnalyticBorderedDiagram W → Prop}
    {S : AnalyticBorderedDiagram W} (h : HoldsNearPuncture P S) :
    ∃ r > (0 : ℝ), ∀ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1), s < r → P (shrinkTo S hs) := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨ρ, hρ, hρN⟩ := exists_radius_disjoint (H := S) isOpen_interior.isClosed_compl
    (not_not.2 (mem_interior_iff_mem_nhds.2 hN))
  refine ⟨min ρ 1, lt_min hρ one_pos, fun s hs hsρ => ?_⟩
  refine h _ (surfaceMatchOfSelf hs (A := (AlphaCurves.self S).shrink hs.1 hs.2)
    (B := (BetaCurves.self S).shrink hs.2) S.transverse) ⟨Equiv.refl _, fun _ => image_id _⟩
    ⟨Equiv.refl _, fun _ => image_id _⟩ (fun _ => image_id _) ?_
    ⟨_, isDiscEnd_shrinkTo hs (hsρ.trans_le (min_le_right _ _))⟩
    fun i => isPreconnected_arc_inter_closure hs (hsρ.trans_le (min_le_right _ _)) i
  intro y hy
  exact ⟨y, interior_subset (not_not.1 (disjoint_left.1 (hρN s (hsρ.trans_le (min_le_left _ _)))
    (closure_source_shrinkTo_subset hs (hsρ.trans_le (min_le_right _ _)) hy))), rfl⟩

end FloerTheory.BorderedUniqueness.Glue

end
