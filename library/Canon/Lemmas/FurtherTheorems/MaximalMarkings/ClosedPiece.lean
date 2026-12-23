/-
Pieces of a marking which are closed surfaces.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoPieces
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# Closed pieces of a marking

A closed surface which meets no cut is a piece.  So an F-move which removes the only cut of a closed
sphere leaves a marking with one cut less.

## Main results

* `FurtherTheorems.MaximalMarkings.isCutComponent_of_isOfType`: closed surfaces are pieces.
* `FurtherTheorems.MaximalMarkings.isCutIn_of_sphere`: a cut in a closed sphere.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {C : Set (Set S)} {M N : Marking X}

/-- A closed surface off the cuts is a piece. -/
theorem isCutComponent_of_isOfType (X : ESurface I S) {W : Set S} {g : ℕ}
    (hW : IsOfType W g 0 0) (hr : W ⊆ region I C) : IsCutComponent I C W := by
  have := isCompact_iff_compactSpace.2 hW.compactSpace
  have hWc : IsConnected W := isConnected_iff_connectedSpace.2 hW.connectedSpace
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx => IsPlanarAt.mem_nhds_of_subtype hx
    (isPlanarAt_of_notMem_boundary X (mem_region.1 (hr hx)).1) (hW.isPlanarAt ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hWc.nonempty
  refine ⟨x, hr hx, Subset.antisymm (hWc.isPreconnected.subset_connectedComponentIn hx hr) ?_⟩
  exact isPreconnected_connectedComponentIn.subset_isClopen ⟨this.isClosed, hWo⟩
    ⟨x, mem_connectedComponentIn (hr hx), hx⟩

/-- The marking before an F-move in a closed sphere has one cut more there. -/
theorem isCutIn_of_sphere {U c : Set S} (hU : IsOfType U 0 0 0) (h : Marking.AgreeOutside U N M)
    (hN : {d ∈ N.curves | d ⊆ U} = {c}) (hM : {d ∈ M.curves | d ⊆ U} = ∅) : IsCutIn U N M := by
  have hM' : {c ∈ M.curves | ¬ c ⊆ U} = M.curves := sep_eq_self_iff_mem_true.2 fun c hc hcU =>
    hM.subset ⟨hc, hcU⟩
  obtain ⟨D, hD, hDU⟩ := h.2.1
  have hMU : ∀ d ∈ M.curves, ∀ x ∈ d, x ∉ U := fun d hd x hx hxU => hM.subset ⟨hd,
    subset_of_isPreconnected hDU (M.isSimpleClosedCurve d hd).isConnected.isPreconnected
      (fun y hy => mem_region.2 ⟨disjoint_left.1 (M.disjoint_boundary d hd) hy, fun d' hd' hyd' =>
        (mem_region.1 (subset_region hDU hxU)).2 d' hd' (by_contra fun hxd' =>
          disjoint_left.1 (M.pairwise_disjoint hd (hD hd') fun e => hxd' (e ▸ hx)) hy hyd')⟩)
      ⟨x, hx, hxU⟩⟩
  refine ⟨isCutComponent_of_isOfType X hU fun x hx => mem_region.2 ⟨(mem_region.1
    (subset_region hDU hx)).1, fun d hd hxd => hMU d hd x hxd hx⟩, ⟨c, ?_, ?_⟩, ?_, h.2.2.2.2.1⟩
  · exact (hN.superset rfl).2
  · rw [← hM', ← h.2.2.1, insert_eq, ← hN]
    ext c
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · rw [h.2.2.2.1]
    exact sdiff_eq_left.2 (disjoint_left.2 fun x hx => by
      obtain ⟨d, hd, hxd⟩ := M.points_subset hx
      exact hMU d hd x hxd)

end FurtherTheorems.MaximalMarkings
