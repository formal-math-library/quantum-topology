/-
A Z-move is determined by the new distinguished edge.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves

/-!
# The target of a Z-move

In each piece only one edge is distinguished.  So the new distinguished edge shows in which piece a
Z-move has changed it, and it determines the new marking.

## Main result

* `FurtherTheorems.MaximalMarkings.IsZMove.eq_of_mem`
-/

open scoped Manifold ContDiff
open Set FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N N' : Marking X} {A B : Set S}

/-- **The new distinguished edge determines a Z-move.** -/
theorem IsZMove.eq_of_mem (h : IsZMove M N) (h' : IsZMove M N') (hB : B ∉ M.distinguished)
    (hN : B ∈ N.distinguished) (hN' : B ∈ N'.distinguished) : N = N' := by
  obtain ⟨U, hU, hBU⟩ := exists_piece_of_mem_edges M (h.2.2.1 ▸ N.distinguished_subset hN)
  obtain ⟨D, hD⟩ := (exists_seamsIn_distinguished M hU).resolve_left fun h₀ => h₀.subset hBU
  have hDU := hD.superset rfl
  have key : ∀ {L : Marking X}, IsZMove M L → B ∈ L.distinguished →
      L.distinguished = insert B (M.distinguished \ {D}) := by
    rintro L ⟨hc, -, he, A, hA, B', hB', hd⟩ hL
    obtain rfl : B = B' := (hd.subset hL).resolve_right fun h => hB h.1
    suffices D = A by rw [hd, this]
    by_contra hDA
    obtain ⟨D', hD'⟩ := (exists_seamsIn_distinguished L (hc ▸ hU)).resolve_left fun h₀ =>
      (he ▸ h₀).subset hBU
    have h₁ : D = D' := hD'.subset ⟨hd.superset (.inr ⟨hDU.1, hDA⟩), hDU.2⟩
    have h₂ : B = D' := hD'.subset ⟨hL, hBU.2⟩
    exact hB (h₂.trans h₁.symm ▸ hDU.1)
  exact Marking.ext (h.1.symm.trans h'.1) (h.2.1.symm.trans h'.2.1)
    (h.2.2.1.symm.trans h'.2.2.1) ((key h hN).trans (key h' hN').symm)

end FurtherTheorems.MaximalMarkings
