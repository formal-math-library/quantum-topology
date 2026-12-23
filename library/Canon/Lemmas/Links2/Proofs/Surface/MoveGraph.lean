import Canon.FurtherTheory.LocalChange
import Canon.Surface.MarkingComplex

/-!
# The graph of moves of markings as a graph of local changes

The graph of moves `Surface.moveGraph` joins two classes of markings of a surface that have members
which differ only inside one piece of type `(0, 3)`, `(0, 4)` or `(1, 1)`.  The official graph of
local changes `FurtherTheory.localChangeGraph` is defined for any structures up to equivalence and
any family of small regions.

## Main results

* `moveGraph_eq`: the graph of moves is the graph of local changes of markings up to isotopy in
  these pieces.
* `mem_moveCells_iff`: the same holds for the cells attached along closed walks.
-/

open scoped Manifold ContDiff

namespace Published2.Links.MoveGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (X : Surface.ESurface I S)

/-- The graph of moves is the official graph of local changes of the markings of `X` up to isotopy,
for agreement outside a set and the sets of type `(0, 3)`, `(0, 4)` or `(1, 1)` as small regions,
for every surface `X`. -/
theorem moveGraph_eq :
    Surface.moveGraph X =
      FurtherTheory.localChangeGraph (Surface.Marking.setoid X) Surface.Marking.AgreeOutside
        {U : Set S | Surface.Marking.IsMovePiece U} := by
  refine congrArg SimpleGraph.fromRel (funext fun a => funext fun b => propext ⟨?_, ?_⟩)
  · rintro ⟨M, M', U, hM, hM', hU, h⟩
    exact ⟨U, hU, M, M', hM, hM', h⟩
  · rintro ⟨U, hU, M, M', hM, hM', h⟩
    exact ⟨M, M', U, hM, hM', hU, h⟩

/-- The cells of the complex of markings are the official cells of the complex of local changes,
when the larger regions are those of type `(0, b)` with `b ≤ 5` or `(1, b)` with `b ≤ 2`: a closed
walk in the graph of moves is attached in the one complex exactly when it is attached in the
other. -/
theorem mem_moveCells_iff {a : Surface.MarkingClass X} (p : (Surface.moveGraph X).Walk a a) :
    p ∈ Surface.moveCells X a ↔
      p.mapLe (moveGraph_eq X).le ∈
        FurtherTheory.localChangeCells (Surface.Marking.setoid X) Surface.Marking.AgreeOutside
          {U : Set S | Surface.Marking.IsMovePiece U} {U | Surface.Marking.IsRelationPiece U} a := by
  have hs : (p.mapLe (moveGraph_eq X).le).support = p.support := p.support_mapLe_eq_support _
  constructor
  · rintro (⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁, h₂, hd, a₁, a₁', a₂, a₂', hp⟩ | ⟨U, l, hU, hp, hl⟩)
    · exact .inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁, h₂, hd, a₁, a₁', a₂, a₂', hs.trans hp⟩
    · exact .inr ⟨U, hU, l, hl, hs.trans hp⟩
  · rintro (⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁, h₂, hd, a₁, a₁', a₂, a₂', hp⟩ | ⟨U, hU, l, hl, hp⟩)
    · exact .inl ⟨M, M₁, M₁₂, M₂, U₁, U₂, h₁, h₂, hd, a₁, a₁', a₂, a₂', hs.symm.trans hp⟩
    · exact .inr ⟨U, l, hU, hs.symm.trans hp, hl⟩

end Published2.Links.MoveGraph
