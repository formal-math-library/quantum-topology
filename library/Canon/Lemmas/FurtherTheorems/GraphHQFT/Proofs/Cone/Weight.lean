/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# The sum over a cone

Triangles with a common vertex `w` move: a new vertex `w'` comes next to `w` in the order, and over
every triangle at `w` there is a tetrahedron.  The sum over the labels and states of these
tetrahedra, with those of the old triangles fixed, makes a function of the old triangles from one of
the new triangles.

All triangles have the same corner `l` at `w`.  They are indexed by `ι`; their edges at `w`,
opposite the other two corners in increasing order, are indexed by `α` and `β`.

## Main definitions

* `FurtherTheorems.GraphHQFT.coneWeight`: the weight of the tetrahedron over a triangle.
* `FurtherTheorems.GraphHQFT.coneSum`: the sum over the cone.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The weight of the tetrahedron over a triangle** with the corner `l` at `w`.  The edge
between `w` and `w'` has the label `e`, the side opposite `l` has the label `y`, and the other two
sides have the labels `x₀` and `x₁`, in increasing order of the opposite corners, and the new
labels `x₀'` and `x₁'`.  The states `t₀` and `t₁` are on the triangles between these sides and
their new copies, `s` is on the old triangle and `r` on the new one.  The vertex `w'` comes after
`w` or before it. -/
def coneWeight {k J : Type*} (g : _root_.StateSum.TetWeights k J ℕ) :
    Fin 3 → Bool → J → J → J → J → J → J → ℕ → ℕ → ℕ → ℕ → k
  | 0, true, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g e x₁ x₁' y x₀' x₀ r s t₀ t₁
  | 0, false, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g e x₁' x₁ y x₀ x₀' s r t₀ t₁
  | 1, true, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g x₁ x₁' e x₀' x₀ y t₀ r s t₁
  | 1, false, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g x₁' x₁ e x₀ x₀' y t₀ s r t₁
  | 2, true, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g y x₁ x₀ e x₀' x₁' t₀ t₁ r s
  | 2, false, e, y, x₀, x₁, x₀', x₁', t₀, t₁, s, r => g y x₁' x₀' e x₀ x₁ t₀ t₁ s r

/-- The degree of the new label of an edge at `w`, where `x` is that of the old one and `e` that of
the edge between `w` and `w'`.  The vertex `w` is the lower end of the edge or the upper one. -/
def spokeDegree {G : Type*} [Group G] : (low after : Bool) → (e x : G) → G
  | true, true, e, x => x * e⁻¹
  | true, false, e, x => x * e
  | false, true, e, x => e * x
  | false, false, e, x => e⁻¹ * x

/-- The vertex `w` is the lower end of the edges of the first kind, and of those of the second
kind. -/
def isLower (l : Fin 3) : Bool × Bool :=
  (l != 2, l == 0)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- The number of states of the triangle between an edge at `w`, with the label `x`, and its new
copy, with the label `x'`. -/
def spokeRank : (low after : Bool) → (e x x' : R.Label) → ℕ
  | true, true, e, x, x' => R.rank x' x e
  | true, false, e, x, x' => R.rank x x' e
  | false, true, e, x, x' => R.rank e x' x
  | false, false, e, x, x' => R.rank e x x'

/-- The number of states of a triangle with the label `y` opposite the corner `l` and the labels
`x₀` and `x₁` on the other sides. -/
def cornerRank : (l : Fin 3) → (y x₀ x₁ : R.Label) → ℕ
  | 0, y, x₀, x₁ => R.rank y x₀ x₁
  | 1, y, x₀, x₁ => R.rank x₀ y x₁
  | 2, y, x₀, x₁ => R.rank x₀ x₁ y

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open scoped Classical in
/-- **The sum over a cone** of a function `F` of the labels and states of the new triangles, for
the labels `y`, `x₀` and `x₁` and the states `s` of the old triangles.  The label of the edge
between `w` and `w'` has the degree `g`.  The tetrahedron over a triangle `i` is positive if
`sign i`. -/
def coneSum (l : Fin 3) (after : Bool) (sign : ι → Bool) (fst : ι → α) (snd : ι → β) (g : G)
    (y : ι → R.Label) (x₀ : α → R.Label) (x₁ : β → R.Label) (s : ι → ℕ)
    (F : (α → R.Label) → (β → R.Label) → (ι → ℕ) → k) : k :=
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ * ∑ e ∈ R.labelsOfDegree g, R.weight e *
    ∑ μ ∈ Fintype.piFinset fun a =>
      R.labelsOfDegree (spokeDegree (isLower l).1 after e.1 (x₀ a).1),
    ∑ ν ∈ Fintype.piFinset fun b =>
      R.labelsOfDegree (spokeDegree (isLower l).2 after e.1 (x₁ b).1),
      ((∏ a, R.weight (μ a)) * ∏ b, R.weight (ν b)) *
        ∑ t ∈ Fintype.piFinset fun a =>
          Finset.range (spokeRank R (isLower l).1 after e (x₀ a) (μ a)),
        ∑ u ∈ Fintype.piFinset fun b =>
          Finset.range (spokeRank R (isLower l).2 after e (x₁ b) (ν b)),
        ∑ r ∈ Fintype.piFinset fun i =>
          Finset.range (cornerRank R l (y i) (μ (fst i)) (ν (snd i))),
          F μ ν r * ∏ i, coneWeight (if sign i then R.gp else R.gn) l after e (y i) (x₀ (fst i))
            (x₁ (snd i)) (μ (fst i)) (ν (snd i)) (t (fst i)) (u (snd i)) (s i) (r i)

end FurtherTheorems.GraphHQFT

end
