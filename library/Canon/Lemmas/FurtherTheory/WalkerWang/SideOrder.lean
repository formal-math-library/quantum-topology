/-
The order of points round a hexagon at a node.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Defs
import Mathlib.Data.Prod.Lex

/-!
# The order of points round a hexagon at a node

A point on a side of a hexagon at a node has the number of its end, whether it is on the corner
after it, and an index on its side. Counting counterclockwise from one of the points orders them as
their places on a circle of twelve do, and only the order on each side matters.

## Main definitions

* `FurtherTheory.WalkerWang.spotArc`: the position of a point counted from another.

## Main results

* `FurtherTheory.WalkerWang.spotArc_lt_congr`: only the order on each side matters.
* `FurtherTheory.WalkerWang.spotArc_lt_of_separates`: chords that do not separate do not cross.
-/

namespace FurtherTheory.WalkerWang

/-- A point on a side of a hexagon at a node: the number of an end, whether it is on the corner
after it, and the index on the side. -/
abbrev Spot : Type := Fin 3 × Bool × ℕ

/-- The number of ends passed from one point to another, counterclockwise. -/
def spotLegs (a b : Spot) : ℕ :=
  if a.1 = b.1 then if toLex (b.2.1, b.2.2) < toLex (a.2.1, a.2.2) then 3 else 0
  else if a.1 + 1 = b.1 then 1 else 2

/-- The position of the second point counted counterclockwise from the first. -/
def spotArc (a b : Spot) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (spotLegs a b, toLex (b.2.1, b.2.2))

/-- New indices keep the order of two points if they are on one side. -/
def SameOrder (a b : Spot) (i j : ℕ) : Prop :=
  a.1 = b.1 → a.2.1 = b.2.1 → (a.2.2 < b.2.2 ↔ i < j) ∧ (b.2.2 < a.2.2 ↔ j < i)

/-- The ends passed are those passed with the new indices. -/
theorem spotLegs_congr {a b : Spot} {i j : ℕ} (h : SameOrder a b i j) :
    spotLegs a b = spotLegs (a.1, a.2.1, i) (b.1, b.2.1, j) := by
  simp only [spotLegs]
  by_cases hk : a.1 = b.1
  · simp only [if_pos hk, Prod.Lex.toLex_lt_toLex]
    by_cases hc : a.2.1 = b.2.1
    · simp only [hc, lt_irrefl, false_or, true_and, (h hk hc).2]
    · simp [Ne.symm hc]
  · simp only [if_neg hk]

/-- Equally many ends are passed on the way to two points only if they have one number. -/
theorem eq_of_spotLegs_eq {a b c : Spot} (h : spotLegs a b = spotLegs a c) : b.1 = c.1 := by
  have h₃ : ∀ p q r : Fin 3, p ≠ q → p + 1 ≠ q → p ≠ r → p + 1 ≠ r → q = r := by decide
  unfold spotLegs at h
  split_ifs at h <;> grind

/-- **Only the order on each side matters.** -/
theorem spotArc_lt_congr {a b c : Spot} {i j l : ℕ} (hab : SameOrder a b i j)
    (hac : SameOrder a c i l) (hbc : SameOrder b c j l) :
    spotArc a b < spotArc a c ↔
      spotArc (a.1, a.2.1, i) (b.1, b.2.1, j) < spotArc (a.1, a.2.1, i) (c.1, c.2.1, l) := by
  simp only [spotArc, Prod.Lex.toLex_lt_toLex, ← spotLegs_congr hab, ← spotLegs_congr hac]
  refine or_congr Iff.rfl (and_congr_right fun hl => or_congr Iff.rfl ?_)
  exact and_congr_right fun hc => (hbc (eq_of_spotLegs_eq hl) hc).1

/-- The place of a place counted from another on a circle of twelve. -/
def relPlace (a b : ℕ) : ℕ := if a ≤ b then b - a else b + 12 - a

/-- The place of a point of index `0` or `1`. -/
def spotPlace (a : Fin 3) (c : Bool) (i : Fin 2) : ℕ := 4 * a + 2 * c.toNat + i

/-- Positions are ordered as places on the circle. -/
theorem spotArc_lt_iff : ∀ (a b c : Fin 3) (u v w : Bool) (i j l : Fin 2),
    spotArc (a, u, i) (b, v, j) < spotArc (a, u, i) (c, w, l) ↔
      relPlace (spotPlace a u i) (spotPlace b v j) <
        relPlace (spotPlace a u i) (spotPlace c w l) := by
  decide +kernel

/-- A chord does not mind at which of its ends it is begun. -/
theorem separates_comm (a b x : ℕ) : separates a b x = separates b a x := by
  simp [separates, min_comm a b, max_comm a b]

/-- Of two chords with four ends, if the first does not separate the ends of the second then the
second does not separate those of the first. -/
theorem separates_symm {a b c d : ℕ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h : separates a b c = separates a b d) :
    separates c d a = separates c d b := by
  simp only [separates, decide_eq_decide] at h ⊢
  rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂ <;>
    simp only [min_eq_left h₁, min_eq_right h₁, max_eq_left h₁, max_eq_right h₁,
      min_eq_left h₂, min_eq_right h₂, max_eq_left h₂, max_eq_right h₂] at h ⊢ <;> omega

/-- If a chord does not separate two places and one of them comes before its far end, counted
from its near end, so does the other. -/
theorem relPlace_lt_of_separates {a b c d : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12)
    (hd : d < 12) (hbd : b ≠ d) (hca : c ≠ a)
    (h : separates a b c = separates a b d) (hlt : relPlace a c < relPlace a b) :
    relPlace a d < relPlace a b := by
  simp only [separates, decide_eq_decide] at h
  simp only [relPlace] at hlt ⊢
  rcases le_total a b with h₁ | h₁ <;>
    simp only [min_eq_left h₁, min_eq_right h₁, max_eq_left h₁, max_eq_right h₁] at h <;>
    split_ifs at hlt ⊢ <;> omega

/-- The place of a point is one of twelve. -/
theorem spotPlace_lt (a : Fin 3) (c : Bool) (i : Fin 2) : spotPlace a c i < 12 := by
  have := a.isLt
  have := i.isLt
  cases c <;> simp only [spotPlace, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- A place determines its point. -/
theorem spotPlace_injective {a b : Fin 3} {u v : Bool} {i j : Fin 2}
    (h : spotPlace a u i = spotPlace b v j) : a = b ∧ u = v ∧ i = j := by
  have := i.isLt
  have := j.isLt
  cases u <;> cases v <;> simp only [spotPlace, Bool.toNat_false, Bool.toNat_true] at h <;>
    simp [Fin.ext_iff] <;> omega

/-- The place by index is the place by whether the point is first. -/
theorem spotPlace_eq_sidePlace (a : Fin 3) (c first : Bool) :
    spotPlace a c (if first then 0 else 1) = sidePlace (a, c) first := by
  cases first <;> simp [spotPlace, sidePlace]

/-- **Chords that do not separate do not cross**: if the chord from `x` to `x'` does not separate
`z` and `z'` and `z` comes before `x'`, counted from `x`, so does `z'`. -/
theorem spotArc_lt_of_separates {x x' z z' : Fin 3 × Bool × Fin 2}
    (hxz : z ≠ x) (hz'x' : z' ≠ x')
    (hsep : separates (spotPlace x.1 x.2.1 x.2.2) (spotPlace x'.1 x'.2.1 x'.2.2)
        (spotPlace z.1 z.2.1 z.2.2) =
      separates (spotPlace x.1 x.2.1 x.2.2) (spotPlace x'.1 x'.2.1 x'.2.2)
        (spotPlace z'.1 z'.2.1 z'.2.2))
    (hlt : spotArc (x.1, x.2.1, x.2.2) (z.1, z.2.1, z.2.2) <
      spotArc (x.1, x.2.1, x.2.2) (x'.1, x'.2.1, x'.2.2)) :
    spotArc (x.1, x.2.1, x.2.2) (z'.1, z'.2.1, z'.2.2) <
      spotArc (x.1, x.2.1, x.2.2) (x'.1, x'.2.1, x'.2.2) := by
  obtain ⟨a, u, i⟩ := x
  obtain ⟨b, v, j⟩ := x'
  obtain ⟨c, w, l⟩ := z
  obtain ⟨d, t, m⟩ := z'
  rw [spotArc_lt_iff] at hlt ⊢
  refine relPlace_lt_of_separates (spotPlace_lt _ _ _) (spotPlace_lt _ _ _) (spotPlace_lt _ _ _)
    (spotPlace_lt _ _ _) (fun h => ?_) (fun h => ?_) hsep hlt
  · obtain ⟨rfl, rfl, rfl⟩ := spotPlace_injective h
    exact hz'x' rfl
  · obtain ⟨rfl, rfl, rfl⟩ := spotPlace_injective h
    exact hxz rfl

end FurtherTheory.WalkerWang
