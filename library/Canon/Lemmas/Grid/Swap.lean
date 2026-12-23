/-
The kinds of grid moves used in the proof that the grid τ-invariant is unchanged by a grid move.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.Diagram

/-!
# Commutations of columns and of rows, stabilizations next to an `X`

The invariance of grid homology under the grid moves is proved kind by kind.

* A commutation exchanges two adjacent columns or two adjacent rows; the two cases are named
  `Grid.Diagram.IsColumnCommutation` and `Grid.Diagram.IsRowCommutation`.  The vertical circle
  can be cut at two places that separate the decorations of the two columns
  (`Grid.Diagram.OnOneArc.exists_cut`).
* A stabilization may place the new column anywhere; `Grid.Diagram.IsStabilizationX` is the case
  in which it stands next to the column of the `X` of the row that is split, so that the block of
  four squares around the common corner of the three decorations involved holds two `X`s and the
  new `O`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid diagram `G'` arises from `G` by a commutation of two adjacent columns `i` and
`j = i + 1`: on the vertical circle, the `O` and the `X` of column `j` both lie on one of the two
open arcs cut out by the `O` and the `X` of column `i`, and the two columns exchange their
decorations. -/
def IsColumnCommutation (G G' : Diagram n) : Prop :=
  ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) ∧
    G'.O = G.O * Equiv.swap i j ∧ G'.X = G.X * Equiv.swap i j

/-- If the decorations at `c` and `d` lie on one arc between `a` and `b`, the circle can be cut at
two places `ra ≠ rb` such that `c` and `d` lie on the half-open arc from `ra` to `rb` and `a` and
`b` on the half-open arc from `rb` to `ra`. -/
theorem OnOneArc.exists_cut {a b c d : Fin n} (h : OnOneArc a b c d) :
    ∃ ra rb : Fin n, ra ≠ rb ∧ InArc ra rb c ∧ InArc ra rb d ∧ InArc rb ra a ∧ InArc rb ra b := by
  rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · refine ⟨finRotate n a, b, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · have hv := coe_finRotate_eq a
        simp only [InOpenArc, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
        split_ifs at hv <;> omega
  · refine ⟨finRotate n b, a, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · have hv := coe_finRotate_eq b
        simp only [InOpenArc, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at *
        split_ifs at hv <;> omega

/-- The grid diagram `G'` arises from `G` by a commutation of two adjacent rows `i` and
`j = i + 1`: on the horizontal circle, the `O` and the `X` of row `j` both lie on one of the two
open arcs cut out by the `O` and the `X` of row `i`, and the two rows exchange their
decorations. -/
def IsRowCommutation (G G' : Diagram n) : Prop :=
  ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧
    OnOneArc (G.O.symm i) (G.X.symm i) (G.O.symm j) (G.X.symm j) ∧
    G'.O = Equiv.swap i j * G.O ∧ G'.X = Equiv.swap i j * G.X

/-- A commutation is a commutation of columns or a commutation of rows. -/
theorem isCommutation_iff {G G' : Diagram n} :
    G.IsCommutation G' ↔ G.IsColumnCommutation G' ∨ G.IsRowCommutation G' :=
  Iff.rfl

/-- The grid diagram `G'`, of grid number `n + 1`, arises from `G` by a stabilization in which the
new column stands next to the column of the `X` of the row that is split: in the notation of
`Grid.Diagram.IsStabilization`, the new column `p` stands immediately to the left or immediately
to the right of the column `c` of the `X` of the row `j`.  The block of four squares around the
common corner of the three decorations involved then holds that `X`, the new `O` in the same row,
and the new `X` in the other row. -/
def IsStabilizationX (G : Diagram n) (G' : Diagram n.succ) : Prop :=
  ∃ (j : Fin n) (p rO rX : Fin n.succ),
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      (∃ c : Fin n, G.X c = j ∧
        ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)) ∧
      (∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)) ∧
      (∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)) ∧
      G'.O p = rX ∧ G'.X p = rO

/-- A stabilization next to an `X` is a stabilization. -/
theorem IsStabilizationX.isStabilization {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilizationX G') : G.IsStabilization G' := by
  obtain ⟨j, p, rO, rX, hr, -, hO, hX, hOp, hXp⟩ := h
  exact ⟨j, p, rO, rX, hr, hO, hX, hOp, hXp⟩

end Diagram

end Grid
