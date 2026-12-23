import Canon.Khovanov.Odd.EdgeMap
import Canon.Lemmas.Lee.CycleCertificate
import Canon.Published2.BracketDegree

/-!
# Edges between tables of circles and their degrees

The check of a cycle of Lee's complex works with tables of the circles of a state, in natural
numbers.  Its edges between two tables are the official edges of the cube of resolutions, and its
degree of a table with labels is the official degree of an enhanced state.
-/

namespace Published2.Links.Khovanov

open Diagram KhovanovB

/-- Two tables of states of a diagram are joined by an edge that changes the crossing number `c` if
and only if the cube of resolutions has an official edge from the first state to the second one that
changes this crossing. The two bounds say that the tables belong to states of the diagram; they are
part of the check of a table. -/
theorem isEdgeTo_iff (D : PD) {T T' : CircleTable} (hT : T.bits < 2 ^ D.numCrossings)
    (hT' : T'.bits < 2 ^ D.numCrossings) (c : ℕ) :
    T.IsEdgeTo T' c ↔ ∃ e : OddKhovanov.Edge D,
      e.source = stateOf D T.bits ∧ (e.crossing : ℕ) = c ∧ e.target = stateOf D T'.bits := by
  constructor
  · rintro ⟨h, h'⟩
    have hc : c < D.numCrossings := by
      by_contra hc
      have hle : 2 ^ D.numCrossings ≤ 2 ^ c := Nat.pow_le_pow_right two_pos (not_lt.1 hc)
      exact absurd (Nat.right_le_or.trans_eq h') (hT'.trans_le hle).not_ge
    exact ⟨⟨(stateOf D T.bits, ⟨c, hc⟩), h⟩, rfl, rfl,
      (update_stateOf T.bits ⟨c, hc⟩).trans (congrArg (stateOf D) h')⟩
  · rintro ⟨⟨⟨s, k⟩, hk⟩, rfl, rfl, h⟩
    refine ⟨hk, stateOf_inj (Nat.or_lt_two_pow hT ?_) hT' ((update_stateOf T.bits k).symm.trans h)⟩
    exact Nat.pow_lt_pow_right one_lt_two k.isLt

/-- **Degrees**: the degree of a table of circles with labels `L` is the official degree of the
enhanced state with these circles and labels. -/
theorem bracketDegree_termState {D : PD} (K : Numbering D) {depth : ℕ} {T : CircleTable}
    (hT : T.IsValid D.numCrossings K.edge K.over depth) (L : ℕ) :
    bracketDegree (T.termState D L) = T.degreeNum D.numCrossings L :=
  CircleTable.qDegree_termState K hT L

end Published2.Links.Khovanov
