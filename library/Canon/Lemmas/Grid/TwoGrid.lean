/-
The toroidal grid of size two: its empty rectangles.
-/
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Data.Fintype.Perm

/-!
# The grid of size two

On the toroidal grid of size `2` no rectangle has an interior point, so from every grid state
`x` there are exactly two empty rectangles, `Grid.TwoGrid.rect x 0 1` and `Grid.TwoGrid.rect x 1 0`
(`Grid.TwoGrid.filter_src_eq`). These are the rectangles of the smallest examples of the grid
complex, the diagrams of grid number two such as `Grid.Diagram.unknotTwo`.
-/

namespace Grid

namespace TwoGrid

open Equiv

/-- On the grid of size `2` every rectangle is empty. -/
theorem emptyAt (x : Perm (Fin 2)) (a b : Fin 2) : EmptyAt x a b := by
  intro i hi
  exact absurd hi (by revert a b i; decide)

/-- The empty rectangle on the grid of size `2` that starts at the state `x` and has its left
side on the vertical circle `a` and its right side on `b`. -/
def rect (x : Perm (Fin 2)) (a b : Fin 2) (hab : a ≠ b) : EmptyRectB 2 :=
  EmptyRectB.ofCols x a b hab (emptyAt x a b)

/-- The two empty rectangles from a state of the grid of size `2` are different. -/
theorem rect_ne (x : Perm (Fin 2)) :
    rect x 0 1 (by decide) ≠ rect x 1 0 (by decide) :=
  fun h => absurd (show (0 : Fin 2) = 1 from congrArg (fun r => r.rect.left) h) (by decide)

/-- An empty rectangle of the grid of size `2` starts at `x` exactly when it is one of the two
rectangles `rect x 0 1` and `rect x 1 0`. -/
theorem src_eq_iff (x : Perm (Fin 2)) (r : EmptyRectB 2) :
    r.src = x ↔ r = rect x 0 1 (by decide) ∨ r = rect x 1 0 (by decide) := by
  constructor
  · intro h
    have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases key _ _ r.rect.left_ne_right with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (EmptyRectB.ext_cols h h1 h2)
    · exact Or.inr (EmptyRectB.ext_cols h h1 h2)
  · rintro (rfl | rfl) <;> rfl

/-- The empty rectangles from a state `x` of the grid of size `2`. -/
theorem filter_src_eq (x : Perm (Fin 2)) :
    (Finset.univ.filter fun r : EmptyRectB 2 => r.src = x) =
      {rect x 0 1 (by decide), rect x 1 0 (by decide)} := by
  ext r
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, src_eq_iff]
  simp

end TwoGrid

end Grid
