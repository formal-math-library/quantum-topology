/-
Pictures which are read from isotopic foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Pictures which are read from isotopic foams

An isotopy of foams which are vertical below and above the square is a *tube*; tubes are put above
each other and beside each other.  Two pictures are isotopic when they are read from the ends of a
tube.  To see that they are, it is enough to draw a family of pictures over the strip `0 ≤ im ≤ 1`,
a *model*.

## Main definitions

* `FoamCat.SpaceFoam.IsRow`: the gaps of a web over a line.
* `FoamCat.SpaceFoam.IsTube`: isotopies of foams which are vertical below and above the square.
* `FoamCat.SpaceFoam.AreIsotopic`: pictures which are read from isotopic foams.
* `FoamCat.SpaceFoam.IsModel`: families of pictures over a strip.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

/-- The product of the differences of `a` and the places `xs` of the letters `k` of the word `x`. -/
noncomputable def rowProd (xs : List ℝ) (x : List ℕ) (k : ℕ) (a : ℝ) : ℝ :=
  ((xs.zip x).map fun p => if p.2 = k then a - p.1 else 1).prod

/-- The functions `h k` are the gaps between `N` sheets over a line, for a web with the vertices
`x`, which lie over the interval from `-1` to `1`; on the right the cuts of `O` are open. -/
structure IsRow (N : ℕ) (O : Finset ℕ) (x : List ℕ) (h : ℕ → ℝ → ℝ) : Prop where
  /-- The vertices are cuts between the sheets. -/
  colour : ∀ k ∈ x, 0 < k ∧ k < N
  /-- There are the sheets `0, …, N - 1`. -/
  outer : ∀ k, k = 0 ∨ N ≤ k → ∀ a, h k a = 1
  /-- The vertices from left to right. -/
  exists_rowProd : ∃ xs : List ℝ, xs.length = x.length ∧ xs.Pairwise (· < ·) ∧
    (∀ a ∈ xs, |a| < 1) ∧ ∀ k, 0 < k → k < N → ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ a, 0 < e a) ∧
      ∀ a, h k a = (if k ∈ O then e a else -e a) * rowProd xs x k a

variable {ι : Type} (κ : ι → ℕ × ℕ × ℕ)

/-- An isotopy of foams which are vertical below and above the square: there the gaps are `h k` and
`h' k`. -/
structure IsTube (N : ℕ) (F : ℝ → SpaceFoam ι) (h h' : ℕ → ℝ → ℝ) : Prop extends
    IsIsotopy κ N F where
  /-- The gaps below the square. -/
  below : ∀ s k z, z.im ≤ -1 → (F s).gap k z = h k z.re
  /-- The gaps above the square. -/
  above : ∀ s k z, 1 ≤ z.im → (F s).gap k z = h' k z.re

/-- The pictures `A` and `B` from the word `x` to the word `y` are read from isotopic foams with `N`
sheets; the cuts of `O` are open on the right. -/
def AreIsotopic (N : ℕ) (O : Finset ℕ) (x y : List ℕ) (A B : List Layer) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (κ : ι → ℕ × ℕ × ℕ) (F : ℝ → SpaceFoam ι) (h h' : ℕ → ℝ → ℝ),
    IsTube κ N F h h' ∧ IsRow N O x h ∧ IsRow N O y h' ∧
      (F 0).Reads κ (-1) x A 1 y ∧ (F 1).Reads κ (-1) x B 1 y

/-- A family of pictures over the strip `0 ≤ im ≤ 1`, for the times from `0` to `1`, which leads
from the word `x` at the bottom to the word `y` at the top. -/
structure IsModel (N : ℕ) (O : Finset ℕ) (x y : List ℕ) (F : ℝ → SpaceFoam ι) : Prop where
  /-- The gaps depend smoothly on the time and the point. -/
  gap : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℂ => (F q.1).gap k q.2
  /-- The dots depend smoothly on the time. -/
  contDiff_dot : ∀ i, ContDiff ℝ ∞ fun s => (F s).dot i
  /-- There are the sheets `0, …, N - 1`. -/
  outer : ∀ s k, k = 0 ∨ N ≤ k → ∀ z, (F s).gap k z = 1
  /-- The bottom does not move. -/
  bottom : IsRow N O x (fun k a => (F 0).gap k a) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ∀ a : ℝ, (F s).gap k a = (F 0).gap k a
  /-- The top does not move. -/
  top : IsRow N O y (fun k a => (F 0).gap k ⟨a, 1⟩) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ∀ a : ℝ, (F s).gap k ⟨a, 1⟩ = (F 0).gap k ⟨a, 1⟩
  /-- The sides do not move. -/
  side : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k z, 0 ≤ z.im → z.im ≤ 1 → 1 ≤ |z.re| → (F s).gap k z ≠ 0
  /-- The seams are smooth curves. -/
  seam : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k z, 0 < z.im → z.im < 1 → (F s).gap k z = 0 →
    dx ((F s).gap k) z ≠ 0 ∨ dt ((F s).gap k) z ≠ 0
  /-- Two seams which touch cross each other transversally. -/
  vertex : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l z, 0 < z.im → z.im < 1 → k < l → (F s).gap k z = 0 →
    (F s).gap l z = 0 → (∃ m, k < m ∧ m < l ∧ 0 < (F s).gap m z) ∨
      dx ((F s).gap k) z * dt ((F s).gap l) z ≠ dt ((F s).gap k) z * dx ((F s).gap l) z
  /-- No three seams touch in one point. -/
  corner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l m z, 0 < z.im → z.im < 1 → k < l → l < m →
    (F s).gap k z = 0 → (F s).gap l z = 0 → (F s).gap m z = 0 → ∃ i, k < i ∧ i < m ∧
      0 < (F s).gap i z
  /-- The dots sit in the interior of their facets, at the height `1 / 2`. -/
  dot : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i b a j, κ i = (b, a, j) → j < a ∧ b + a ≤ N ∧
    |((F s).dot i).re| < 1 ∧ ((F s).dot i).im = 1 / 2 ∧
    0 < (F s).gap b ((F s).dot i) ∧ 0 < (F s).gap (b + a) ((F s).dot i) ∧
    ∀ k, b < k → k < b + a → (F s).gap k ((F s).dot i) < 0

end FoamCat.SpaceFoam
