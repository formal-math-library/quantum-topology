import Canon.Lemmas.Grid.LegacyRect
import Canon.Lemmas.Grid.RectPair

/-!
# Empty rectangles on a toroidal grid in two versions

A rectangle that starts at a grid state `x` is determined by the vertical circles carrying its left
and its right side. Accordingly the library says twice what it means for such a rectangle to be
empty: `Grid.EmptyAt x a b` asks it of two columns, `Grid.Rectangle.IsEmptyFor` of a rectangle
given by its four sides. This file proves that the two agree.

## Main definitions

* `Published.Links.GridRectangle.ofColumns`: the rectangle starting at a state that has its sides
  on two given vertical circles.
* `Published.Links.GridRectangle.emptyRectEquiv`: the empty rectangles from one state to another
  are the pairs of different columns satisfying `Grid.EmptyAt` whose exchange leads from the one
  state to the other.

## Main results

* `Published.Links.GridRectangle.emptyAt_iff`: `Grid.EmptyAt` holds for two different columns
  exactly when the rectangle between them satisfies `Grid.Rectangle.IsEmptyFor`.
* `Published.Links.GridRectangle.isEmptyFor_iff`: conversely, a rectangle connecting two states
  satisfies `Grid.Rectangle.IsEmptyFor` exactly when its two vertical sides satisfy
  `Grid.EmptyAt`.
-/

namespace Published.Links.GridRectangle

variable {n : ℕ} {x y : Equiv.Perm (Fin n)} {a b : Fin n}

/-- The rectangle that starts at the grid state `x` and has its left side on the vertical circle
`a` and its right side on the vertical circle `b`: its lower left and its upper right corner are
the points of `x` on these two circles. -/
def ofColumns (x : Equiv.Perm (Fin n)) (hab : a ≠ b) : Grid.Rectangle n where
  left := a
  right := b
  bottom := x a
  top := x b
  left_ne_right := hab
  bottom_ne_top := x.injective.ne hab

/-- Every rectangle that connects `x` to some state is the rectangle `ofColumns` between its two
vertical sides. -/
theorem eq_ofColumns {r : Grid.Rectangle n} (h : r.Connects x y) :
    r = ofColumns x r.left_ne_right := by
  obtain ⟨left, right, bottom, top, hne, hne'⟩ := r
  obtain ⟨h1, h2, -⟩ := h
  simp only at h1 h2
  subst h1 h2
  rfl

/-- The rectangle `ofColumns x hab` connects `x` to a single state, which arises from `x` by
exchanging the values at `a` and `b`. -/
theorem ofColumns_connects_iff (x y : Equiv.Perm (Fin n)) (hab : a ≠ b) :
    (ofColumns x hab).Connects x y ↔ y = x * Equiv.swap a b := by
  constructor
  · rintro ⟨-, -, h3, h4, h5⟩
    ext c : 1
    by_cases ha : c = a
    · rw [ha, Grid.mul_swap_apply_left]
      exact h3
    by_cases hb : c = b
    · rw [hb, Grid.mul_swap_apply_right]
      exact h4
    · rw [Grid.mul_swap_apply_of_ne x ha hb]
      exact (h5 c ha hb).symm
  · rintro rfl
    exact ⟨rfl, rfl, Grid.mul_swap_apply_left x a b, Grid.mul_swap_apply_right x a b,
      fun _ ha hb => (Grid.mul_swap_apply_of_ne x ha hb).symm⟩

/-- **Empty rectangles in two versions.** For two different columns `a` and `b`, the condition
`Grid.EmptyAt x a b` says exactly that the rectangle starting at `x` with its left side on `a` and
its right side on `b` is empty in the sense of `Grid.Rectangle.IsEmptyFor`. -/
theorem emptyAt_iff (x : Equiv.Perm (Fin n)) (hab : a ≠ b) :
    Grid.EmptyAt x a b ↔ (ofColumns x hab).IsEmptyFor x := by
  simp only [Grid.EmptyAt, Grid.Rectangle.IsEmptyFor, Grid.Legacy.isInterior_iff, not_and]
  rfl

/-- A rectangle connecting `x` to `y` is empty in the sense of `Grid.Rectangle.IsEmptyFor` exactly
when its two vertical sides satisfy `Grid.EmptyAt`. -/
theorem isEmptyFor_iff {r : Grid.Rectangle n} (h : r.Connects x y) :
    r.IsEmptyFor x ↔ Grid.EmptyAt x r.left r.right := by
  rw [emptyAt_iff x r.left_ne_right, ← eq_ofColumns h]

/-- For equal columns, between which there is no rectangle, `Grid.EmptyAt` holds. -/
theorem emptyAt_self (x : Equiv.Perm (Fin n)) (a : Fin n) : Grid.EmptyAt x a a :=
  fun _ h => (h.ne rfl).elim

/-- The empty rectangles connecting `x` to `y` correspond one to one to the pairs of different
columns `(a, b)` satisfying `Grid.EmptyAt x a b` for which `y` arises from `x` by exchanging the
values at `a` and `b`; a rectangle goes to its left and its right side. -/
def emptyRectEquiv (x y : Equiv.Perm (Fin n)) :
    Grid.EmptyRect x y ≃ {p : Fin n × Fin n //
      p.1 ≠ p.2 ∧ y = x * Equiv.swap p.1 p.2 ∧ Grid.EmptyAt x p.1 p.2} where
  toFun r := ⟨(r.1.left, r.1.right), r.1.left_ne_right,
    (ofColumns_connects_iff x y r.1.left_ne_right).1 (eq_ofColumns r.2.1 ▸ r.2.1),
    (isEmptyFor_iff r.2.1).1 r.2.2⟩
  invFun p := ⟨ofColumns x p.2.1, (ofColumns_connects_iff x y p.2.1).2 p.2.2.1,
    (emptyAt_iff x p.2.1).1 p.2.2.2⟩
  left_inv r := Subtype.ext (eq_ofColumns r.2.1).symm
  right_inv _ := rfl

end Published.Links.GridRectangle
