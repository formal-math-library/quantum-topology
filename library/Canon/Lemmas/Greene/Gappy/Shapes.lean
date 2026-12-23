/-
The families of standard bases with a gappy vector and no tight vector.
-/
import Canon.Lemmas.Greene.DecomposableStructure
import Mathlib.Order.Interval.Finset.Nat

/-!
# Standard bases with one gappy vector

A standard basis of `n` vectors with no tight and one gappy vector is given by the first support
indices `low` of the just right vectors and three numbers `g`, `k`, `j`: the gappy vector has
index `g` and support `{k} ∪ {j, …, g - 1}`.  This file lists the families to which Section 7 of
Greene's paper on the lens space realisation problem reduces such a basis.

The list in print lacks two families, both with a vector of norm four right after the gappy one:
`IsExtraShape₁`, which extends the fifth family of Lemma 7.2, and `IsExtraShape₂`, which extends
the second one.  The changemakers `(1, 1, 2, 3, 4, 9)` and `(1, 1, 2, 2, 3, 7)` belong to them.

## Main definitions

* `Greene.Gappy.HasOneGap`: the description of the supports.
* `Greene.Gappy.IsNothingShape₁`, …, `IsNothingShape₅`: the forms of Lemma 7.2.
* `Greene.Gappy.IsBaseShape₁`, …, `IsBaseShape₃`: the forms of Lemma 7.3.
* `Greene.Gappy.IsTriangleShape`, `IsExtraShape₁`, `IsExtraShape₂`.
* `Greene.Gappy.IsGappyShape`: the whole list, with what follows the index `g`.
-/

namespace Greene.Gappy

open Finset JustRight

/-- The supports `supp` below the diagonal of vectors of index `1, …, n` are intervals starting at
`low`, except that of index `g`, which is `{k} ∪ [j, g)` with `k + 1 < j < g`. -/
def HasOneGap (supp : ℕ → Finset ℕ) (low : ℕ → ℕ) (g k j n : ℕ) : Prop :=
  g ≤ n ∧ 1 ≤ k ∧ k + 1 < j ∧ j < g ∧ supp g = insert k (Ico j g) ∧
    ∀ i, 1 ≤ i → i ≤ n → i ≠ g → low i < i ∧ supp i = Ico (low i) i

variable (low : ℕ → ℕ) (g k j n : ℕ)

/-- The vectors of index in `[a, b)` have norm two. -/
def SmallBetween (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → low i + 1 = i

/-- Lemma 7.2(1). -/
def IsNothingShape₁ : Prop :=
  ∃ s, 2 ≤ s ∧ k + 1 = s ∧ j = s + 1 ∧ s + 2 < g ∧ SmallBelow low s ∧ low s = 0 ∧
    low (s + 1) = s ∧ low (s + 2) + 1 = s ∧ SmallBetween low (s + 3) g

/-- Lemma 7.2(2). -/
def IsNothingShape₂ : Prop :=
  ∃ s, 2 ≤ s ∧ s ≤ k + 1 ∧ j = k + 2 ∧ SmallBelow low s ∧ low s = 0 ∧
    IsExpandedFrom low s (k + 1) ∧ Big low (k + 1) ∧ SmallBetween low (k + 2) g

/-- Lemma 7.2(3). -/
def IsNothingShape₃ : Prop :=
  ∃ s, 2 ≤ s ∧ k = s ∧ j = s + 2 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) + 1 = s ∧
    low (s + 2) = s ∧ SmallBetween low (s + 3) g

/-- Lemma 7.2(4). -/
def IsNothingShape₄ : Prop :=
  k = 1 ∧ j + 1 < g ∧ low 1 = 0 ∧ low 2 = 0 ∧ SmallBetween low 3 j ∧ low j = 1 ∧
    low (j + 1) + 1 = j ∧ SmallBetween low (j + 2) g

/-- Lemma 7.2(5). -/
def IsNothingShape₅ : Prop :=
  k = 1 ∧ low 1 = 0 ∧ low 2 = 0 ∧ SmallBetween low 3 j ∧ low j = 1 ∧
    SmallBetween low (j + 1) g

/-- Lemma 7.3(1). -/
def IsBaseShape₁ : Prop :=
  ∃ s, 2 ≤ s ∧ k = s ∧ j = s + 2 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) + 1 = s ∧
    low (s + 2) + 1 = s ∧ SmallBetween low (s + 3) g

/-- Lemma 7.3(2). -/
def IsBaseShape₂ : Prop :=
  k = 1 ∧ j = 3 ∧ low 1 = 0 ∧ low 2 = 0 ∧ low 3 = 0 ∧ SmallBetween low 4 g

/-- Lemma 7.3(3). -/
def IsBaseShape₃ : Prop :=
  ∃ s, 2 ≤ s ∧ k + 1 = s ∧ j = s + 1 ∧ s + 2 < g ∧ SmallBelow low s ∧ low s = 0 ∧
    low (s + 1) = s ∧ low (s + 2) = s ∧ SmallBetween low (s + 3) g

/-- Lemma 7.4: a triangle at the vector after the gappy one. -/
def IsTriangleShape : Prop :=
  ∃ s, 2 ≤ s ∧ k + 1 = s ∧ j = s + 1 ∧ g = s + 2 ∧ g < n ∧ SmallBelow low s ∧ low s = 0 ∧
    low (s + 1) = s ∧ low (g + 1) + 1 = s ∧ SmallBetween low (g + 2) (n + 1)

/-- The family missing in print that extends Lemma 7.2(5). -/
def IsExtraShape₁ : Prop :=
  k = 1 ∧ g = j + 1 ∧ g < n ∧ low 1 = 0 ∧ low 2 = 0 ∧ SmallBetween low 3 j ∧ low j = 1 ∧
    low (g + 1) + 1 = j ∧ SmallBetween low (g + 2) (n + 1)

/-- The family missing in print that extends Lemma 7.2(2). -/
def IsExtraShape₂ : Prop :=
  ∃ s, 2 ≤ s ∧ k + 1 = s ∧ j = s + 1 ∧ g = s + 2 ∧ g < n ∧ SmallBelow low s ∧ low s = 0 ∧
    low (s + 1) = s ∧ low (g + 1) = s ∧ SmallBetween low (g + 2) (n + 1)

/-- Nothing follows `g`, or a vector of norm three followed by vectors of norm two. -/
def HasShortTail : Prop :=
  g = n ∨ (g < n ∧ low (g + 1) + 1 = g ∧ SmallBetween low (g + 2) (n + 1))

/-- The standard bases of linear changemaker lattices with a gappy and no tight vector (Greene,
Proposition 7.5, with the two families missing there). -/
def IsGappyShape : Prop :=
  (g = n ∧ IsNothingShape₂ low g k j) ∨
    ((IsNothingShape₁ low g k j ∨ IsNothingShape₃ low g k j ∨ IsNothingShape₄ low g k j ∨
        IsNothingShape₅ low g k j ∨ IsBaseShape₁ low g k j ∨ IsBaseShape₂ low g k j ∨
        IsBaseShape₃ low g k j) ∧ HasShortTail low g n) ∨
    IsTriangleShape low g k j n ∨ IsExtraShape₁ low g k j n ∨ IsExtraShape₂ low g k j n

end Greene.Gappy
