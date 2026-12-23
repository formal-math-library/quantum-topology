/-
Words of small arcs between points of a line, and the circles of two such words.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Common

/-!
# Words of small arcs

A crossingless matching of points of a line is made by putting in small arcs, one after the other:
each joins two new neighbouring points.  The matching is written as the list of the places of its
arcs, the arc put in last first.  Two matchings of the same points form circles when one is drawn
above the line and the other below.

The closure of a braid word is folded so that every crossing gets four neighbouring points of its
own: for every letter, the two strands that cross and the strands on their right are bent once.  The
crossings then lie below the line, and above the line there is a matching.

## Main definitions

* `SymplecticKhovanov.ArcWord.partner u`: the matching of the word `u`.
* `SymplecticKhovanov.ArcWord.circles m u v`: the circles of two words with `m` arcs.
* `SymplecticKhovanov.ArcWord.upper u w`, `SymplecticKhovanov.ArcWord.lower u w`: the arcs that a
  braid word `w` adds to `u` above and below the line.
-/

namespace SymplecticKhovanov.ArcWord

/-- The place of the point `x` of a line after `l` new points have been put in after the first `r`
points. -/
def skip (r l x : ℕ) : ℕ := if x < r then x else x + l

/-- The matching `a` of points of a line, with an arc between two new neighbouring points put in
after the first `i` points. -/
def cup (i : ℕ) (a : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i else skip i 2 (a (if x < i then x else x - 2))

/-- The matching of a word of small arcs; the arc put in last is the first of the list. -/
def partner : List ℕ → ℕ → ℕ
  | [] => id
  | i :: u => cup i (partner u)

/-- Every arc is put in between the points that are there. -/
def Fits : List ℕ → Prop
  | [] => True
  | i :: u => i ≤ 2 * u.length ∧ Fits u

/-- The circles formed by the arcs of two words with `m` arcs. -/
def circles (m : ℕ) (u v : List ℕ) : Setoid (Fin (2 * m)) :=
  Relation.EqvGen.setoid fun x y => partner u x = y ∨ partner v x = y

/-- The word of `q` nested arcs after the first `r` points. -/
def nest : ℕ → ℕ → List ℕ
  | 0, _ => []
  | q + 1, r => (r + q) :: nest q r

theorem skip_of_le {r l x : ℕ} (h : r ≤ x) : skip r l x = x + l := if_neg (by omega)

theorem skip_of_lt {r l x : ℕ} (h : x < r) : skip r l x = x := if_pos h

/-- A point that is not new. -/
theorem exists_skip_eq {i l y m : ℕ} (h : ¬(i ≤ y ∧ y < i + l)) (hy : y < m + l) (hi : i ≤ m) :
    ∃ z < m, skip i l z = y := by
  refine ⟨if y < i then y else y - l, ?_⟩
  unfold skip
  split_ifs <;> omega

theorem skip_skip {r q j : ℕ} (h1 : r ≤ j) (h2 : j ≤ r + 2 * q) (x : ℕ) :
    skip j 2 (skip r (2 * q) x) = skip r (2 * (q + 1)) x := by
  unfold skip
  split_ifs <;> omega

/-- A new arc leaves the old ones alone. -/
theorem cup_skip (i : ℕ) (a : ℕ → ℕ) (x : ℕ) : cup i a (skip i 2 x) = skip i 2 (a x) := by
  have h : skip i 2 x ≠ i ∧ skip i 2 x ≠ i + 1 ∧
      (if skip i 2 x < i then skip i 2 x else skip i 2 x - 2) = x := by
    unfold skip
    split_ifs <;> omega
  rw [cup, if_neg h.1, if_neg h.2.1, h.2.2]

theorem partner_partner (u : List ℕ) (x : ℕ) : partner u (partner u x) = x := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih =>
    change cup i (partner u) (cup i (partner u) x) = x
    by_cases h : x = i ∨ x = i + 1
    · unfold cup
      split_ifs <;> omega
    · obtain ⟨z, -, rfl⟩ := exists_skip_eq (i := i) (l := 2) (y := x) (m := max i x) (by omega)
        (by omega) (by omega)
      rw [cup_skip, cup_skip, ih]

theorem partner_lt {u : List ℕ} (hu : Fits u) {x : ℕ} (hx : x < 2 * u.length) :
    partner u x < 2 * u.length := by
  induction u generalizing x with
  | nil => exact absurd hx (Nat.not_lt_zero x)
  | cons i u ih =>
    obtain ⟨h1, h2⟩ := hu
    rw [List.length_cons] at hx ⊢
    change cup i (partner u) x < _
    by_cases h : i ≤ x ∧ x < i + 2
    · unfold cup
      split_ifs <;> omega
    · obtain ⟨z, h3, rfl⟩ := exists_skip_eq h hx h1
      have h4 := ih h2 h3
      rw [cup_skip]
      unfold skip
      split_ifs <;> omega

/-! ### Nested arcs -/

theorem length_nest (q r : ℕ) : (nest q r).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [nest, ih]

theorem fits_nest {q r : ℕ} {u : List ℕ} (hr : r ≤ 2 * u.length) (hu : Fits u) :
    Fits (nest q r ++ u) := by
  induction q with
  | zero => exact hu
  | succ q ih =>
    refine ⟨?_, ih⟩
    change r + q ≤ 2 * (nest q r ++ u).length
    rw [List.length_append, length_nest]
    omega

/-- Nested arcs leave the old ones alone. -/
theorem partner_nest_skip (q r : ℕ) (u : List ℕ) (x : ℕ) :
    partner (nest q r ++ u) (skip r (2 * q) x) = skip r (2 * q) (partner u x) := by
  induction q with
  | zero => simp [nest, skip]
  | succ q ih =>
    change cup (r + q) (partner (nest q r ++ u)) _ = _
    rw [← skip_skip (j := r + q) (by omega) (by omega), cup_skip, ih,
      skip_skip (by omega) (by omega)]

/-- The partners in nested arcs. -/
theorem partner_nest {q r x : ℕ} (u : List ℕ) (h1 : r ≤ x) (h2 : x < r + 2 * q) :
    partner (nest q r ++ u) x = 2 * r + 2 * q - 1 - x := by
  induction q generalizing x with
  | zero => omega
  | succ q ih =>
    change cup (r + q) (partner (nest q r ++ u)) x = _
    by_cases h3 : x = r + q ∨ x = r + q + 1
    · unfold cup
      split_ifs <;> omega
    · obtain ⟨y, rfl, h4, h5⟩ : ∃ y, skip (r + q) 2 y = x ∧ r ≤ y ∧ y < r + 2 * q := by
        refine ⟨if x < r + q then x else x - 2, ?_⟩
        unfold skip
        split_ifs <;> omega
      rw [cup_skip, ih h4 h5]
      unfold skip
      split_ifs <;> omega

/-! ### The arcs of a braid word -/

variable {n : ℕ}

/-- The arcs that the folded braid word `w` adds to `u` above the line: for a letter at the strands
`i` and `i + 1`, nested arcs that bend all strands from `i` on. -/
def upper (u : List ℕ) (w : List (Fin (n - 1) × Bool)) : List ℕ :=
  w.foldl (fun u x => nest (n - x.1) x.1 ++ u) u

/-- The arcs that the folded braid word `w` adds to `u` below the line when every crossing is
replaced by two strands that run down the braid (`true`) or that turn back (`false`). -/
def lower (u : List ℕ) (w : List (Fin (n - 1) × Bool)) : List ℕ :=
  w.foldl (fun u x => (2 * n - 2 - x.1 + x.2.toNat) :: nest (n - 1 - x.1) n ++ u) u

theorem upper_concat (u : List ℕ) (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool) :
    upper u (w ++ [x]) = nest (n - x.1) x.1 ++ upper u w := by
  simp [upper]

theorem lower_concat (u : List ℕ) (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool) :
    lower u (w ++ [x]) = (2 * n - 2 - x.1 + x.2.toNat) :: (nest (n - 1 - x.1) n ++ lower u w) := by
  simp [lower]

theorem length_upper_concat (u : List ℕ) (w : List (Fin (n - 1) × Bool))
    (x : Fin (n - 1) × Bool) : (upper u (w ++ [x])).length = (n - x.1) + (upper u w).length := by
  rw [upper_concat, List.length_append, length_nest]

theorem length_lower (u : List ℕ) (w : List (Fin (n - 1) × Bool)) :
    (lower u w).length = (upper u w).length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have := x.1.isLt
    simp only [length_upper_concat, lower_concat, List.length_append, List.length_cons,
      length_nest, ih]
    omega

theorem length_le_length_upper (u : List ℕ) (w : List (Fin (n - 1) × Bool)) :
    u.length ≤ (upper u w).length := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w x ih => rw [length_upper_concat]; omega

theorem fits_upper {u : List ℕ} (hu : Fits u) (hn : n ≤ 2 * u.length)
    (w : List (Fin (n - 1) × Bool)) : Fits (upper u w) := by
  induction w using List.reverseRecOn with
  | nil => exact hu
  | append_singleton w x ih =>
    have h1 := length_le_length_upper u w
    rw [upper_concat]
    exact fits_nest (by omega) ih

theorem fits_lower {u : List ℕ} (hu : Fits u) (hn : n ≤ 2 * u.length)
    (w : List (Fin (n - 1) × Bool)) : Fits (lower u w) := by
  induction w using List.reverseRecOn with
  | nil => exact hu
  | append_singleton w x ih =>
    have h1 := length_le_length_upper u w
    have h2 := x.1.isLt
    have h3 : x.2.toNat ≤ 1 := Bool.toNat_le x.2
    rw [← length_lower] at h1
    rw [lower_concat]
    refine ⟨?_, fits_nest (by omega) ih⟩
    rw [List.length_append, length_nest]
    omega

end SymplecticKhovanov.ArcWord
