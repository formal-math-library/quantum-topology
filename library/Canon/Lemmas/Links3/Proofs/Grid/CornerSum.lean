/-
The sum of two grid diagrams at two corner squares as a merge.
-/
import Canon.Lemmas.Grid.ConnectedSum.CornerSum
import Canon.Published3.Grid.ElementaryMoves
import Canon.Published3.Grid.SplitUnion

/-!
# The sum of two grid diagrams at two corner squares

A proof adds two grid diagrams, the first with an `O` in its upper right square and the second with
an `O` in its lower left square.  The first row and the first column of the second diagram are put
last, and this last column exchanges its `X` with the last column of the first diagram.  In the
official sum by a merge the first column of the second diagram keeps its place, next to the last
column of the first diagram.  So the two sums differ by the place of one column.

## Main definitions

* `Published3.Links.CornerSum.firstRowLast`: a grid diagram with its first row put last.
* `Published3.Links.CornerSum.lastColumnTo`: a grid diagram with its last column put further left.

## Main results

* `Published3.Links.CornerSum.isCornerSum_iff`: the two sums agree up to the place of this column.
-/

open Fin

namespace Published3.Links.CornerSum

variable {m o k : ℕ}

/-- The grid diagram `G` with its first row put last. -/
def firstRowLast (G : _root_.Grid.Diagram k) : _root_.Grid.Diagram k where
  O := (finRotate k).symm * G.O
  X := (finRotate k).symm * G.X
  O_ne_X i h := G.O_ne_X i ((finRotate k).symm.injective h)

/-- To put the first row last is an official shift, which does not change the link. -/
theorem isElementaryShift_firstRowLast (G : _root_.Grid.Diagram k) :
    Published3.Grid.IsElementaryShift G (firstRowLast G) :=
  ⟨_, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- The cyclic permutation of the columns `m, …, m + k - 1` that puts the last column to the place
`m`. -/
def backPerm (m k : ℕ) : Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr 1 (finRotate k).symm)

/-- The grid diagram `G` with its last column put between the first `m` columns and the others. -/
def lastColumnTo (m : ℕ) (G : _root_.Grid.Diagram (m + k)) : _root_.Grid.Diagram (m + k) where
  O := G.O * backPerm m k
  X := G.X * backPerm m k
  O_ne_X i := G.O_ne_X (backPerm m k i)

/-- The split union of `G₁` and of `G₂` with its first row put last, in terms of the permutations of
the two blocks of lines. -/
private theorem blockPerm_lineConj_mul (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    _root_.Grid.Diagram.blockPerm x (_root_.Grid.lineConj y) * backPerm (o + 1) k =
      finSumFinEquiv.permCongr (Equiv.sumCongr x ((finRotate k).symm * y)) := by
  rw [backPerm, _root_.Grid.Diagram.blockPerm, _root_.Grid.lineConj, ← Equiv.permCongr_mul,
    Equiv.Perm.sumCongr_mul, mul_one]
  exact congrArg (fun z => finSumFinEquiv.permCongr (Equiv.sumCongr x z))
    (mul_inv_cancel_right ((finRotate k).symm * y) (finRotate k))

/-- The sum of `G₁` and `G₂` at their corner squares with an `O` is the official sum by a merge,
when its last column is put next to the columns of `G₁` and the first row of `G₂` is put last. -/
theorem isCornerSum_iff [NeZero k] (G₁ : _root_.Grid.Diagram (o + 1)) (G₂ : _root_.Grid.Diagram k)
    (G : _root_.Grid.Diagram (o + 1 + k)) :
    G.IsCornerSum G₁ G₂ ↔ G₁.O (last o) = last o ∧ G₂.O 0 = 0 ∧
      Published3.Grid.IsMergeSum G₁ (firstRowLast G₂) (lastColumnTo (o + 1) G) := by
  have hO : G.O * backPerm (o + 1) k = (Published3.Grid.splitUnion G₁ (firstRowLast G₂)).O ↔
      G.O = _root_.Grid.Diagram.blockPerm G₁.O (_root_.Grid.lineConj G₂.O) := by
    conv_rhs => rw [← mul_left_inj (backPerm (o + 1) k), blockPerm_lineConj_mul]
    rfl
  have hX : G.X * backPerm (o + 1) k = (Published3.Grid.splitUnion G₁ (firstRowLast G₂)).X *
        Equiv.swap ((last o).castAdd k) ((0 : Fin k).natAdd (o + 1)) ↔
      G.X = _root_.Grid.Diagram.blockPerm G₁.X (_root_.Grid.lineConj G₂.X) *
        Equiv.swap (castAdd k (last o)) (_root_.Grid.cornerLine 0) := by
    have h1 : backPerm (o + 1) k (castAdd k (last o)) = castAdd k (last o) :=
      _root_.Grid.Diagram.blockPerm_castAdd 1 _ _
    have h2 : backPerm (o + 1) k (natAdd (o + 1) 0) = _root_.Grid.cornerLine 0 :=
      _root_.Grid.Diagram.blockPerm_natAdd 1 _ _
    conv_rhs => rw [← mul_left_inj (backPerm (o + 1) k), ← h1, ← h2, mul_assoc,
      ← Equiv.mul_swap_eq_swap_mul, ← mul_assoc, blockPerm_lineConj_mul]
    rfl
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hO.2 h3, last o, 0, rfl, rfl, hX.2 h4⟩
  · rintro ⟨h1, h2, h3, i, j, hi, hj, h4⟩
    obtain rfl : i = last o := Fin.ext (by simpa using hi)
    obtain rfl : j = 0 := Fin.ext hj
    exact ⟨h1, h2, hO.1 h3, hX.1 h4⟩

end Published3.Links.CornerSum
