import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The intervals of a simplex

The intervals `[first, last]` of `{0, …, n}`, ordered by inclusion, are the shape of an
`n`-simplex of correspondences: the edges that move the first end are its backward legs and
those that move the last end its forward legs.

## Main definitions

* `InfinityCat.SpanShape n`: the poset of intervals.
* `InfinityCat.SpanShape.map θ`: the functor of a simplex operator.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

/-- An interval of `{0, …, n}`. -/
@[ext]
structure SpanShape (n : ℕ) : Type u where
  /-- The first end. -/
  first : Fin (n + 1)
  /-- The last end. -/
  last : Fin (n + 1)
  /-- The ends are in order. -/
  first_le_last : first ≤ last

namespace SpanShape

variable {n : ℕ}

/-- Intervals are ordered by inclusion. -/
instance : PartialOrder (SpanShape.{u} n) where
  le x y := y.first ≤ x.first ∧ x.last ≤ y.last
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := SpanShape.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

/-- Inclusion of intervals, read on their ends. -/
theorem le_iff {x y : SpanShape.{u} n} : x ≤ y ↔ y.first ≤ x.first ∧ x.last ≤ y.last :=
  Iff.rfl

/-- The interval of one point. -/
def point (i : Fin (n + 1)) : SpanShape.{u} n :=
  ⟨i, i, le_rfl⟩

/-- A simplex operator carries intervals to intervals. -/
def map {m n : SimplexCategory} (θ : m ⟶ n) : SpanShape.{u} m.len ⥤ SpanShape.{u} n.len :=
  Monotone.functor
    (f := fun x : SpanShape.{u} m.len => (⟨θ.toOrderHom x.first, θ.toOrderHom x.last,
      θ.toOrderHom.monotone x.first_le_last⟩ : SpanShape.{u} n.len))
    fun _ _ h => ⟨θ.toOrderHom.monotone h.1, θ.toOrderHom.monotone h.2⟩

/-- The identity operator keeps intervals. -/
theorem map_id (n : SimplexCategory) : map.{u} (𝟙 n) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- Intervals are carried along composites. -/
theorem map_comp {l m n : SimplexCategory} (θ : l ⟶ m) (ψ : m ⟶ n) :
    map.{u} (θ ≫ ψ) = map θ ⋙ map ψ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

end SpanShape

end InfinityCat
