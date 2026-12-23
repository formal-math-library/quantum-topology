/-
The families of standard bases with a tight vector.
-/
import Canon.Lemmas.Greene.DecomposableStructure
import Mathlib.Order.Interval.Finset.Nat

/-!
# Standard bases with a tight vector

A standard basis of `n` vectors with a tight vector is given by the index `t` of that vector and
the supports `supp j ⊆ [0, j)` of the others.  This file lists the families to which Section 8 of
Greene's paper on the lens space realisation problem reduces such a basis.

The families of Propositions 8.6-8.8 are read up to truncation: the last vector of norm at least
three, of index `m` in print, may be absent.

## Main definitions

* `Greene.Tight.JustRightExcept`: all vectors but the tight one are just right.
* `Greene.Tight.IsTightExpansion`: the step by which a basis grows beyond the tight index.
* `Greene.Tight.IsEightShape`: a vector of norm at least three below the tight index.
* `Greene.Tight.IsExpandedShape`: Proposition 8.5.
* `Greene.Tight.IsBreakableShape₁`, `₂`, `₃`: Propositions 8.6, 8.7 and 8.8.
* `Greene.Tight.IsTightShape`: the whole list.
-/

namespace Greene.Tight

open Finset JustRight

variable (supp : ℕ → Finset ℕ) (low : ℕ → ℕ) (t n : ℕ)

/-- The supports of the vectors of index `1, …, n` other than `t` are the intervals from `low` to
the index. -/
def JustRightExcept : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → j ≠ t → low j < j ∧ supp j = Ico (low j) j

/-- A step beyond the tight index `t`: a vector of norm two, or one whose support starts just
below `t` or a later vector of norm at least three with norm two after it, or, for `t = 1`, a
first vector of norm at least three with support `[1, j)`. -/
def IsTightExpansion (j : ℕ) : Prop :=
  low j + 1 = j ∨
    (Big low j ∧ (low j + 1 = t ∨ Big low (low j + 1)) ∧
      ∀ i, low j + 1 < i → i < j → low i + 1 = i) ∨
    (t = 1 ∧ Big low j ∧ low j = 1 ∧ ∀ i, 1 < i → i < j → low i + 1 = i)

/-- A vector of norm at least three below the tight index: the tight vector is the last one, and
the others are built by expansions from the empty basis. -/
def IsEightShape : Prop :=
  ∃ low s, 2 ≤ s ∧ s < t ∧ n = t ∧ SmallBelow low s ∧ low s = 0 ∧
    IsExpandedFrom low s (t - 1) ∧ JustRightExcept supp low t n

/-- Norm two below the tight index and expansions above it. -/
def IsExpandedShape : Prop :=
  ∃ low, SmallBelow low t ∧ (∀ j, t < j → j ≤ n → IsTightExpansion low t j) ∧
    JustRightExcept supp low t n

/-- After `h` all vectors have norm two, except possibly one with support `[k, m)`. -/
def HasTail (k h : ℕ) : Prop :=
  ∃ m, ∀ i, h < i → i ≤ n → supp i = {i - 1} ∨ (i = m ∧ supp i = Ico k i)

/-- A breakable tight vector of index `1` followed by `-e₂ + e₁ + e₀` and `-e₃ + e₂ + e₀`. -/
def IsBreakableShape₁ : Prop :=
  t = 1 ∧ 3 ≤ n ∧ supp 2 = {0, 1} ∧ supp 3 = {0, 2} ∧
    (HasTail supp n 2 3 ∨ (4 ≤ n ∧ supp 4 = {0, 3} ∧ HasTail supp n 2 4))

/-- A breakable tight vector of index `1`, norm two up to `s`, where the support is `[1, s)`,
and then `-e_{s+1} + e_s + e₀`. -/
def IsBreakableShape₂ : Prop :=
  ∃ s, t = 1 ∧ 2 ≤ s ∧ s + 1 ≤ n ∧ (∀ i, 2 ≤ i → i < s → supp i = {i - 1}) ∧
    supp s = Ico 1 s ∧ supp (s + 1) = {0, s} ∧
    (HasTail supp n s (s + 1) ∨ HasTail supp n (s - 1) (s + 1) ∨
      (s = 2 ∧ 4 ≤ n ∧ supp 4 = {0, 3} ∧ HasTail supp n 2 4))

/-- A breakable tight vector of index at least two, with norm two below it. -/
def IsBreakableShape₃ : Prop :=
  2 ≤ t ∧ t + 2 ≤ n ∧ (∀ i, 1 ≤ i → i < t → supp i = {i - 1}) ∧
    (supp (t + 1) = {t} ∨ supp (t + 1) = {t - 1, t}) ∧ supp (t + 2) = insert (t + 1) (range t) ∧
    (HasTail supp n (t + 1) (t + 2) ∨
      (t + 3 ≤ n ∧ supp (t + 3) = {t - 1, t + 2} ∧ HasTail supp n (t + 1) (t + 3)))

/-- The standard bases of linear changemaker lattices with a tight vector (Greene, Propositions
8.2, 8.5, 8.6, 8.7 and 8.8). -/
def IsTightShape : Prop :=
  IsEightShape supp t n ∨ IsExpandedShape supp t n ∨ IsBreakableShape₁ supp t n ∨
    IsBreakableShape₂ supp t n ∨ IsBreakableShape₃ supp t n

end Greene.Tight
