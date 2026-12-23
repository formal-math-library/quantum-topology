import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.JonesCounting.DartTables
import Canon.Lemmas.JonesCounting.ReadWord

/-!
# The numbers and bits of a normalised oriented diagram, read from its record word

The programs that compute values of the Jones polynomial work on a pair of lists: the numbers of
the record word of an oriented diagram and its three rows of bits (whether the first end of each
crossing lies on the over strand, whether the strand leaves there, and the directions of the
components without crossings). This file reads that pair from the record word alone when the
diagram is normalised.

* `JonesCounting.normalisedBits`, `JonesCounting.isRecordOf_normalisedBits`,
  `JonesCounting.polyTime_normalisedBits`: an oriented diagram is normalised when every crossing
  is numbered from the end at which the under strand enters and every component without
  crossings has the direction `true`; its rows are then `false`, `false` and `true` throughout,
  and they are computed in polynomial time from the numbers of its record word alone.
* `JonesCounting.isRecordOf_readNatsBits_recordCode`: from the record word alone of a normalised
  oriented diagram, the parser `Complexity.readNatsBits` and these rows give the pair.
-/

namespace JonesCounting

open Diagram Diagram.PD Complexity Computability

/-- The three rows of bits of a normalised oriented diagram, read from the list of numbers of its
record word: `false` for each crossing, twice, and `true` for each component without
crossings. -/
def normalisedBits (l : List ℕ) : List Bool :=
  List.replicate (crossingsOf (l, [])) false ++ List.replicate (crossingsOf (l, [])) false ++
    List.replicate (loopsOf (l, [])) true

/-- The numbers of the record word of a normalised oriented diagram, with the rows of bits read
from them, are the numbers and bits of the diagram. -/
theorem isRecordOf_normalisedBits {D : PD} {o : D.Orientation}
    (h : ∀ c, D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4) = false ∧
      o.out ((c, 0) : Fin D.numCrossings × ZMod 4) = false)
    (hdir : ∀ i, o.loopDir i = true) {l : List ℕ}
    (hl : l = D.numCrossings ::
      ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0)) :
    IsRecordOf D o (l, normalisedBits l) := by
  have h0 : IsRecordOf D o (l, (List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4))
      ++ (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        List.ofFn o.loopDir) := ⟨hl, rfl⟩
  have hn : crossingsOf (l, []) = D.numCrossings := h0.crossingsOf_eq
  have hloops : loopsOf (l, []) = D.loops := h0.loopsOf_eq
  refine ⟨hl, ?_⟩
  change normalisedBits l = _
  rw [normalisedBits, hn, hloops]
  congr 1
  · congr 1
    · exact (List.ofFn_const _ _).symm.trans (congrArg List.ofFn (funext fun c => (h c).1.symm))
    · exact (List.ofFn_const _ _).symm.trans (congrArg List.ofFn (funext fun c => (h c).2.symm))
  · exact (List.ofFn_const _ _).symm.trans (congrArg List.ofFn (funext fun i => (hdir i).symm))

/-- The rows of bits of a normalised diagram are computed in polynomial time from the numbers of
its word. -/
theorem polyTime_normalisedBits : PolyTime normalisedBits := by
  have hp : PolyTime fun l : List ℕ => ((l, []) : List ℕ × List Bool) :=
    polyTime_id.prodMk (polyTime_const [])
  have hn : PolyTime fun l : List ℕ => List.replicate (crossingsOf (l, [])) () :=
    polyTime_replicate_crossingsOf hp
  have hloops : PolyTime fun l : List ℕ => List.replicate (loopsOf (l, [])) () :=
    PolyTime.unary_of_le (b := fun l : List ℕ => l.length) (polyTime_loopsOf hp)
      (by fun_prop) fun l => by
        change l.length - 1 - 5 * crossingsOf (l, []) ≤ l.length
        omega
  unfold normalisedBits
  exact ((PolyTime.replicate hn (polyTime_const false)).append
    (PolyTime.replicate hn (polyTime_const false))).append
    (PolyTime.replicate hloops (polyTime_const true))

/-- From the record word alone of a normalised oriented diagram, the numbers that the parser
reads, with the rows of bits read from them, are the numbers and bits of the diagram. -/
theorem isRecordOf_readNatsBits_recordCode {D : PD} {o : D.Orientation}
    (h : ∀ c, D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4) = false ∧
      o.out ((c, 0) : Fin D.numCrossings × ZMod 4) = false)
    (hdir : ∀ i, o.loopDir i = true) :
    IsRecordOf D o ((readNatsBits (D.recordCode o)).1,
      normalisedBits (readNatsBits (D.recordCode o)).1) := by
  rw [recordCode, readNatsBits_natListCode]
  exact isRecordOf_normalisedBits h hdir rfl

end JonesCounting
