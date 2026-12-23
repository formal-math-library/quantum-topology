/-
Left-directed foams in space, and how they are read as words.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Words
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Left-directed foams in space

A left-directed foam meets every line in the direction of the depth in finitely many points.  So it
is the union of the graphs of `N` functions `y_0 ≤ … ≤ y_{N-1}` over the plane, its *sheets*; an
`a`-labelled facet is made of `a` sheets that lie on each other.  A point `z` of the plane has the
height `z.im`.  The distance of the sheets `k - 1` and `k` is the positive part of a smooth
function, the *gap* `k`, which is regular where it vanishes: there the two sheets part along a seam.
Two seams may cross, and six facets meet there, if they touch each other; seams between which some
gap is open pass each other at different depths.

## Main definitions

* `FoamCat.SpaceFoam`: the gaps of a foam and its dots.
* `FoamCat.SpaceFoam.IsLeftDirected`: the left-directed foams.
* `FoamCat.SpaceFoam.IsIsotopy`: the isotopies.
* `FoamCat.SpaceFoam.IsSlice`, `FoamCat.SpaceFoam.IsLayerAt`, `FoamCat.SpaceFoam.Reads`: how the
  slices of a foam, and the foam, are read.
-/

open Set
open scoped ContDiff

namespace FoamCat

/-- The data of a left-directed foam in space: the positive part of `gap k z` is the distance of the
sheets `k - 1` and `k` over the point `z` of the plane, and `dot i` is the point over which the
decoration number `i` sits.  The negative part of a gap has no meaning; the smoothness of the gaps
fixes how the sheets part from each other along a seam. -/
structure SpaceFoam (ι : Type) where
  /-- The gaps between neighbouring sheets. -/
  gap : ℕ → ℂ → ℝ
  /-- The places of the dots. -/
  dot : ι → ℂ

namespace SpaceFoam

/-- The derivative from left to right. -/
noncomputable def dx (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z 1

/-- The derivative upwards. -/
noncomputable def dt (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z Complex.I

variable {ι : Type} (κ : ι → ℕ × ℕ × ℕ) (F : SpaceFoam ι)

/-- The slice of the foam at the height `t`, over the set `I`, is a web whose vertices lie over
different points and have the colours `w` from left to right; there is no dot on it. -/
structure IsSlice (I : Set ℝ) (t : ℝ) (w : List ℕ) : Prop where
  /-- The vertices from left to right. -/
  exists_zip : ∃ xs : List ℝ, xs.length = w.length ∧ xs.Pairwise (· < ·) ∧
    ∀ x k, x ∈ I ∧ F.gap k ⟨x, t⟩ = 0 ↔ (x, k) ∈ xs.zip w
  /-- The seams go up there. -/
  dx_ne_zero : ∀ x ∈ I, ∀ k, F.gap k ⟨x, t⟩ = 0 → dx (F.gap k) ⟨x, t⟩ ≠ 0
  /-- There is no dot. -/
  dot_notMem : ∀ i, (F.dot i).im = t → (F.dot i).re ∉ I

/-- Over the point `z` there is the node `g` and nothing else: a nondegenerate minimum or maximum of
a seam, a crossing of two seams which are not horizontal, or a dot. The dot `i` is the decoration
`e_{j+1}` on a facet of the sheets `b, …, b + a - 1` for `κ i = (b, a, j)`. -/
def IsNodeAt (z : ℂ) : Node → Prop
  | .cup k => F.gap k z = 0 ∧ dx (F.gap k) z = 0 ∧ dx (dx (F.gap k)) z * dt (F.gap k) z < 0 ∧
      (∀ l, l ≠ k → F.gap l z ≠ 0) ∧ ∀ i, F.dot i ≠ z
  | .cap k => F.gap k z = 0 ∧ dx (F.gap k) z = 0 ∧ 0 < dx (dx (F.gap k)) z * dt (F.gap k) z ∧
      (∀ l, l ≠ k → F.gap l z ≠ 0) ∧ ∀ i, F.dot i ≠ z
  | .cross k l => F.gap k z = 0 ∧ F.gap l z = 0 ∧ dx (F.gap k) z ≠ 0 ∧ dx (F.gap l) z ≠ 0 ∧
      dt (F.gap k) z / dx (F.gap k) z < dt (F.gap l) z / dx (F.gap l) z ∧
      (∀ m, m ≠ k → m ≠ l → F.gap m z ≠ 0) ∧ ∀ i, F.dot i ≠ z
  | .dot b a j => (∀ k, F.gap k z ≠ 0) ∧ ∃ i, F.dot i = z ∧ κ i = (b, a, j) ∧
      ∀ i', F.dot i' = z → i' = i

/-- The slice of the foam at the height `t` carries one node and is read as the layer `l`. -/
def IsLayerAt (t : ℝ) (l : Layer) : Prop :=
  ∃ x : ℝ, F.IsNodeAt κ ⟨x, t⟩ l.2.1 ∧ F.IsSlice (Iio x) t l.1 ∧ F.IsSlice (Ioi x) t l.2.2

/-- Between the heights `t₀` and `t₁` the foam is read as the layers `D`, which lead from the word
`x` to the word `y`: these are its nodes from the bottom to the top, and all other slices are webs
read as the words between them. -/
inductive Reads : ℝ → List ℕ → List Layer → ℝ → List ℕ → Prop
  | nil {t₀ t₁ : ℝ} {x : List ℕ} (h : t₀ ≤ t₁) (slice : ∀ t ∈ Icc t₀ t₁, F.IsSlice univ t x) :
      Reads t₀ x [] t₁ x
  | cons {t₀ t t' t₁ : ℝ} {u v y : List ℕ} {g : Node} {D : List Layer} (h₀ : t₀ < t) (h₁ : t < t')
      (below : ∀ s ∈ Ico t₀ t, F.IsSlice univ s (u ++ g.dom ++ v))
      (node : F.IsLayerAt κ t (u, g, v))
      (above : ∀ s ∈ Ioc t t', F.IsSlice univ s (u ++ g.cod ++ v))
      (rest : Reads t' (u ++ g.cod ++ v) D t₁ y) :
      Reads t₀ (u ++ g.dom ++ v) ((u, g, v) :: D) t₁ y

/-- A left-directed foam with `N` sheets.  All seams lie in the strip `|re| < 1`; the slices at the
heights `t` with `1 ≤ |t|` are webs whose vertices lie over different points; the seams are smooth
curves, two seams which touch cross each other transversally, and no three seams touch in one point;
each dot sits in the interior of its facet, over the square `|re| < 1`, `|im| < 1`. -/
structure IsLeftDirected (N : ℕ) : Prop where
  /-- The gaps are smooth functions. -/
  smooth : ∀ k, ContDiff ℝ ∞ (F.gap k)
  /-- There are the sheets `0, …, N - 1`. -/
  outer : ∀ k, k = 0 ∨ N ≤ k → ∀ z, F.gap k z = 1
  /-- The seams lie in a strip. -/
  side : ∀ k z, 1 ≤ |z.re| → F.gap k z ≠ 0
  /-- Below and above the square there are webs. -/
  ends : ∀ t : ℝ, 1 ≤ |t| → ∃ w, F.IsSlice univ t w
  /-- The seams are smooth curves. -/
  seam : ∀ k z, F.gap k z = 0 → fderiv ℝ (F.gap k) z ≠ 0
  /-- Two seams which touch cross each other transversally. -/
  vertex : ∀ k l z, k < l → F.gap k z = 0 → F.gap l z = 0 →
    (∃ m, k < m ∧ m < l ∧ 0 < F.gap m z) ∨
      dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z
  /-- No three seams touch in one point. -/
  corner : ∀ k l m z, k < l → l < m → F.gap k z = 0 → F.gap l z = 0 → F.gap m z = 0 →
    ∃ i, k < i ∧ i < m ∧ 0 < F.gap i z
  /-- The dots sit in the interior of their facets. -/
  dot : ∀ i b a j, κ i = (b, a, j) → j < a ∧ b + a ≤ N ∧ |(F.dot i).re| < 1 ∧ |(F.dot i).im| < 1 ∧
    0 < F.gap b (F.dot i) ∧ 0 < F.gap (b + a) (F.dot i) ∧
    ∀ k, b < k → k < b + a → F.gap k (F.dot i) < 0

/-- An isotopy through left-directed foams, which moves nothing outside the square `|re| < 1`,
`|im| < 1`.  It carries every facet along, so the labels are the same at all times. -/
structure IsIsotopy (N : ℕ) (F : ℝ → SpaceFoam ι) : Prop where
  /-- All foams are left-directed. -/
  isLeftDirected : ∀ s, (F s).IsLeftDirected κ N
  /-- The gaps depend smoothly on the time and the point. -/
  gap : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℂ => (F q.1).gap k q.2
  /-- The dots depend smoothly on the time. -/
  dot : ∀ i, ContDiff ℝ ∞ fun s => (F s).dot i
  /-- Nothing moves outside the square. -/
  fixed : ∀ s k z, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → (F s).gap k z = (F 0).gap k z

/-- The cuts that are open on the right side of a foam. -/
noncomputable def openRight (N : ℕ) : Finset ℕ :=
  letI := Classical.decPred fun k => 0 < F.gap k 1
  {k ∈ Finset.Ioo 0 N | 0 < F.gap k 1}

end SpaceFoam

end FoamCat
