/-
The toroidal grid of size two: a sign assignment, and the signs of every sign assignment.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.TwoGrid
import Mathlib.Tactic.DeriveFintype

/-!
# Sign assignments on the grid of size two

The four empty rectangles of the toroidal grid of size `2` are its four cells.  The function that
gives the sign `+1` to the two cells of the lower row and `-1` to the two cells of the upper row
is a sign assignment, `Grid.TwoGrid.lowerRowSign`.  For every sign assignment, the two rectangles
`Grid.TwoGrid.rect x 0 1` and `Grid.TwoGrid.rect x 1 0` from the transposition, and those from the
identity, have opposite signs (`Grid.TwoGrid.sign_rect_swap_add`, `Grid.TwoGrid.sign_rect_one_add`):
with a rectangle between them, one fills a column and the other fills a row.
-/

namespace Grid

namespace TwoGrid

open Equiv

set_option synthInstance.maxSize 4000 in
/-- A sign assignment on the grid of size `2`, whose four empty rectangles are its four cells: the
two cells of the lower row have the sign `+1`, the two cells of the upper row the sign `-1`. -/
def lowerRowSign : SignAssignment 2 :=
  ⟨fun r => if r.rect.bottom = 0 then 1 else -1, by decide, by decide, by decide⟩

/-- The sign of the rectangle `rect x a b` in `lowerRowSign`: it lies in the row of `x a`. -/
theorem lowerRowSign_sign_rect (x : Perm (Fin 2)) (a b : Fin 2) (hab : a ≠ b) :
    lowerRowSign.sign (rect x a b hab) = if x a = 0 then 1 else -1 :=
  rfl

/-- For every sign assignment on the grid of size `2`, the two rectangles from the transposition
have opposite signs: after the rectangle `rect 1 0 1` from the identity, the first fills the
column `0`, a vertical annulus, and the second fills the row `0`, a horizontal annulus. -/
theorem sign_rect_swap_add (T : SignAssignment 2) :
    ((T.sign (rect (swap 0 1) 0 1 (by decide)) : ℤˣ) : ℤ) +
      ((T.sign (rect (swap 0 1) 1 0 (by decide)) : ℤˣ) : ℤ) = 0 := by
  have hv := T.vert (rect 1 0 1 (by decide)) (rect (swap 0 1) 0 1 (by decide)) (by decide)
    ⟨0, 1, by decide, by decide⟩
  have hh := T.horiz (rect 1 0 1 (by decide)) (rect (swap 0 1) 1 0 (by decide)) (by decide)
    ⟨0, 1, by decide, by decide⟩
  rcases Int.units_eq_one_or (T.sign (rect 1 0 1 (by decide))) with h | h <;>
    rcases Int.units_eq_one_or (T.sign (rect (swap 0 1) 0 1 (by decide))) with h3 | h3 <;>
    rcases Int.units_eq_one_or (T.sign (rect (swap 0 1) 1 0 (by decide))) with h4 | h4 <;>
    rw [h, h3] at hv <;> rw [h, h4] at hh <;> rw [h3, h4] <;> revert hv hh <;> decide

/-- For every sign assignment on the grid of size `2`, the two rectangles from the identity have
opposite signs: before the rectangle `rect (swap 0 1) 0 1` from the transposition, the first
fills the column `0`, a vertical annulus, and the second fills the row `1`, a horizontal
annulus. -/
theorem sign_rect_one_add (T : SignAssignment 2) :
    ((T.sign (rect 1 0 1 (by decide)) : ℤˣ) : ℤ) +
      ((T.sign (rect 1 1 0 (by decide)) : ℤˣ) : ℤ) = 0 := by
  have hv := T.vert (rect 1 0 1 (by decide)) (rect (swap 0 1) 0 1 (by decide)) (by decide)
    ⟨0, 1, by decide, by decide⟩
  have hh := T.horiz (rect 1 1 0 (by decide)) (rect (swap 0 1) 0 1 (by decide)) (by decide)
    ⟨1, 0, by decide, by decide⟩
  rcases Int.units_eq_one_or (T.sign (rect 1 0 1 (by decide))) with h | h <;>
    rcases Int.units_eq_one_or (T.sign (rect 1 1 0 (by decide))) with h2 | h2 <;>
    rcases Int.units_eq_one_or (T.sign (rect (swap 0 1) 0 1 (by decide))) with h3 | h3 <;>
    rw [h, h3] at hv <;> rw [h2, h3] at hh <;> rw [h, h2] <;> revert hv hh <;> decide

/-- The constant function `1` is not the sign function of a sign assignment on the grid of size
`2`: two rectangles that fill a column have signs of product `-1`. -/
theorem sign_ne_one (T : SignAssignment 2) : T.sign ≠ fun _ => 1 := by
  intro hT
  have hv := T.vert (rect 1 0 1 (by decide)) (rect (swap 0 1) 0 1 (by decide)) (by decide)
    ⟨0, 1, by decide, by decide⟩
  rw [hT] at hv
  exact absurd hv (by decide)

end TwoGrid

end Grid
