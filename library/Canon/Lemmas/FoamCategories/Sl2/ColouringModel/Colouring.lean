/-
Two-pigment colourings of ladders with labels in `{0, 1, 2}`.
-/
import Canon.FoamCategories.Sl2.Foam
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-!
# Two-pigment colourings

A label `l ∈ {0, 1, 2}` of an upright is coloured by an `l`-element set of the two pigments, so a
sequence of `m` labels is coloured by telling, for each pigment, on which uprights it sits
(`FoamCat.Sl2.Colouring`). The rung of `E_i` moves one pigment from upright `i + 1` to upright
`i` (`FoamCat.Sl2.Colouring.up`), that of `F_i` moves it back.

* `FoamCat.Sl2.Colouring.count`: the label of an upright.
* `FoamCat.Sl2.Colouring.CanUp`, `FoamCat.Sl2.Colouring.up`: a move and its result.
-/

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The upright `i` of the colour `i`. -/
def lo (i : Fin (m - 1)) : Fin m := ⟨i, by omega⟩

/-- The upright `i + 1` of the colour `i`. -/
def hi (i : Fin (m - 1)) : Fin m := ⟨i + 1, by omega⟩

/-- Two colours have the same first upright only when they are equal. -/
theorem lo_inj {i j : Fin (m - 1)} : lo i = lo j ↔ i = j := by
  simp [lo, Fin.ext_iff]

/-- Two colours have the same second upright only when they are equal. -/
theorem hi_inj {i j : Fin (m - 1)} : hi i = hi j ↔ i = j := by
  simp [hi, Fin.ext_iff]

/-- The two uprights of a colour differ. -/
theorem lo_ne_hi (i : Fin (m - 1)) : lo i ≠ hi i := by
  simp [lo, hi, Fin.ext_iff]

/-- The first upright of `i` is the second one of `j` when `j + 1 = i`. -/
theorem lo_eq_hi_iff {i j : Fin (m - 1)} : lo i = hi j ↔ (j : ℕ) + 1 = i := by
  simp [lo, hi, Fin.ext_iff, eq_comm]

namespace Colouring

/-- Whether a pigment sits on an upright, as an integer. -/
def occ (R : Colouring m) (a : Bool) (s : Fin m) : ℤ := if R a s then 1 else 0

/-- The label of an upright: the number of pigments on it. -/
def count (R : Colouring m) (s : Fin m) : ℤ := occ R false s + occ R true s

/-- The weight at the colour `i` of one pigment. -/
def pigmentWeight (R : Colouring m) (a : Bool) (i : Fin (m - 1)) : ℤ :=
  occ R a (lo i) - occ R a (hi i)

/-- The pigment `a` can be moved from upright `i + 1` to upright `i`. -/
def CanUp (a : Bool) (i : Fin (m - 1)) (R : Colouring m) : Prop :=
  R a (hi i) = true ∧ R a (lo i) = false

/-- The pigment `a` can be moved from upright `i` to upright `i + 1`. -/
def CanDown (a : Bool) (i : Fin (m - 1)) (R : Colouring m) : Prop :=
  R a (lo i) = true ∧ R a (hi i) = false

/-- Move the pigment `a` from upright `i + 1` to upright `i`. -/
def up (a : Bool) (i : Fin (m - 1)) (R : Colouring m) : Colouring m :=
  fun b s => if b = a ∧ s = lo i then true else if b = a ∧ s = hi i then false else R b s

/-- Move the pigment `a` from upright `i` to upright `i + 1`. -/
def down (a : Bool) (i : Fin (m - 1)) (R : Colouring m) : Colouring m :=
  fun b s => if b = a ∧ s = hi i then true else if b = a ∧ s = lo i then false else R b s

variable {a b : Bool} {i : Fin (m - 1)} {R : Colouring m}

/-- Moving a pigment does not change the other pigment. -/
theorem up_of_ne (h : b ≠ a) (s : Fin m) : up a i R b s = R b s := by
  simp [up, h]

/-- A pigment moved up sits on the first upright. -/
@[simp]
theorem up_lo : up a i R a (lo i) = true := by
  simp [up]

/-- A pigment moved up has left the second upright. -/
@[simp]
theorem up_hi : up a i R a (hi i) = false := by
  simp [up, (lo_ne_hi i).symm]

/-- A move does not change a pigment away from its two uprights. -/
theorem up_of_site {s : Fin m} (h₁ : s ≠ lo i) (h₂ : s ≠ hi i) : up a i R b s = R b s := by
  simp [up, h₁, h₂]

/-- What was moved up can be moved down. -/
theorem canDown_up : CanDown a i (up a i R) := ⟨up_lo, up_hi⟩

/-- What was moved down can be moved up. -/
theorem canUp_down : CanUp a i (down a i R) := by
  simp [CanUp, down, lo_ne_hi i]

/-- Moving up undoes moving down. -/
theorem up_down (h : CanDown a i R) : up a i (down a i R) = R := by
  funext b s
  by_cases hs : b = a ∧ s = lo i
  · obtain ⟨rfl, rfl⟩ := hs
    simp [up, h.1]
  by_cases hs' : b = a ∧ s = hi i
  · obtain ⟨rfl, rfl⟩ := hs'
    simp [up, (lo_ne_hi i).symm, h.2]
  simp only [down, up, if_neg hs, if_neg hs']

end Colouring

end FoamCat.Sl2
