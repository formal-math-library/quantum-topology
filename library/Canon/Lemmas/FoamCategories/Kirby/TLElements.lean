import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Basic

/-!
# The Temperley–Lieb relations at loop value two

Elements of a ring with the relations between the generators of a Temperley–Lieb algebra at loop
value `2`.  They need not generate the ring, and further relations may hold between them.
-/

namespace FoamCat.Kirby

/-- Elements of a ring with the Temperley–Lieb relations at loop value `2`. -/
structure TLElements {A : Type*} [Ring A] {n : ℕ} (e : Fin n → A) : Prop where
  /-- A circle evaluates to `2`. -/
  sq : ∀ i, e i * e i = 2 * e i
  /-- The zigzag with a right neighbour. -/
  zigzag_right : ∀ i j : Fin n, (i : ℕ) + 1 = j → e i * e j * e i = e i
  /-- The zigzag with a left neighbour. -/
  zigzag_left : ∀ i j : Fin n, (i : ℕ) + 1 = j → e j * e i * e j = e j
  /-- Distant elements commute. -/
  comm : ∀ i j : Fin n, (i : ℕ) + 1 < j → e i * e j = e j * e i

end FoamCat.Kirby
