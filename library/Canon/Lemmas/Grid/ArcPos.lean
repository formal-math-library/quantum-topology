/-
The positions of the indices of a circle, counted from a base point, and the cyclic arcs
`Grid.InArc` and `Grid.InOpenArc` in terms of them.
-/
import Canon.Lemmas.Grid.Arc

/-!
# Positions on a circle, counted from a base point

`Grid.arcPos a i` is the position of the index `i` on the circle `Fin n`, counted cyclically
upwards from `a`.  Membership in the arcs of the circle becomes a statement on the order of the
positions; for an arc that starts or ends at the base point it is a single inequality.  An
argument about several arcs with a common end is therefore short when the positions are counted
from this end.

* `Grid.inOpenArc_iff_arcPos`, `Grid.inArc_iff_arcPos`: any arc, from any base point.
* `Grid.inOpenArc_base_left`, `Grid.inOpenArc_base_right`, `Grid.inOpenArc_base_mid`,
  `Grid.inArc_base_left`, `Grid.inArc_base_right`: arcs with an end at the base point, or through
  it.
-/

namespace Grid

variable {n : ℕ}

/-- The position of `i` on the circle of `n` indices, counted cyclically upwards from `a`: `0` for
`a` itself, `1` for the next index, and so on up to `n - 1`. -/
def arcPos (a i : Fin n) : ℕ := if a ≤ i then (i : ℕ) - a else (i : ℕ) + n - a

/-- An index has position `0` from itself. -/
theorem arcPos_self (a : Fin n) : arcPos a a = 0 := by
  simp [arcPos]

/-- Different indices have different positions. -/
theorem arcPos_injective (a : Fin n) : Function.Injective (arcPos a) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  unfold arcPos at h
  simp only [Fin.le_def] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- Only the base point has position `0`. -/
theorem arcPos_eq_zero_iff {a i : Fin n} : arcPos a i = 0 ↔ i = a := by
  constructor
  · intro h
    exact arcPos_injective a (h.trans (arcPos_self a).symm)
  · rintro rfl
    exact arcPos_self i

/-- An index other than the base point has a positive position. -/
theorem arcPos_pos {a i : Fin n} (h : i ≠ a) : 0 < arcPos a i :=
  Nat.pos_of_ne_zero fun e => h (arcPos_eq_zero_iff.1 e)

/-- The cyclic order of three indices, read on their positions from a fourth one. -/
theorem inOpenArc_iff_arcPos (a : Fin n) {x z y : Fin n} :
    InOpenArc x z y ↔ (arcPos a x < arcPos a y ∧ arcPos a y < arcPos a z) ∨
      (arcPos a z < arcPos a x ∧ (arcPos a x < arcPos a y ∨ arcPos a y < arcPos a z)) := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have ha := a.isLt
  unfold arcPos InOpenArc
  simp only [Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

/-- An index lies strictly between the base point and `c` exactly when its position is positive
and smaller than that of `c`. -/
theorem inOpenArc_base_left {a c i : Fin n} :
    InOpenArc a c i ↔ 0 < arcPos a i ∧ arcPos a i < arcPos a c := by
  rw [inOpenArc_iff_arcPos a, arcPos_self]
  omega

/-- An index lies strictly between `c` and the base point exactly when `c` is not the base point
and its position is greater than that of `c`. -/
theorem inOpenArc_base_right {a c i : Fin n} :
    InOpenArc c a i ↔ 0 < arcPos a c ∧ arcPos a c < arcPos a i := by
  rw [inOpenArc_iff_arcPos a, arcPos_self]
  omega

/-- The base point lies strictly between `c` and `r` exactly when `r` is not the base point and
comes before `c`. -/
theorem inOpenArc_base_mid {a c r : Fin n} :
    InOpenArc c r a ↔ 0 < arcPos a r ∧ arcPos a r < arcPos a c := by
  rw [inOpenArc_iff_arcPos a, arcPos_self]
  omega

/-- Membership in a half-open interval, by positions from a base point. -/
theorem inArc_iff_arcPos (a : Fin n) {x z y : Fin n} :
    InArc x z y ↔ (arcPos a x ≤ arcPos a y ∧ arcPos a y < arcPos a z) ∨
      (arcPos a z < arcPos a x ∧ (arcPos a x ≤ arcPos a y ∨ arcPos a y < arcPos a z)) := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have ha := a.isLt
  unfold arcPos InArc
  simp only [Fin.le_def, Fin.lt_def]
  split_ifs <;> omega

/-- The half-open interval from the base point to `z` consists of the indices before `z`. -/
theorem inArc_base_left {a z y : Fin n} : InArc a z y ↔ arcPos a y < arcPos a z := by
  rw [inArc_iff_arcPos a, arcPos_self]
  omega

/-- The half-open interval from `x` to the base point, which is not `x`, consists of `x` and the
indices after it. -/
theorem inArc_base_right {a x y : Fin n} (hx : x ≠ a) :
    InArc x a y ↔ arcPos a x ≤ arcPos a y := by
  have := arcPos_pos hx
  rw [inArc_iff_arcPos a, arcPos_self]
  omega

end Grid
