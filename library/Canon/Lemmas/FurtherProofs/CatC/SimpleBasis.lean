/-
Semisimple linear categories through their simple objects.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Bases of simple objects

A `ℂ`-linear category is semisimple, with finite-dimensional morphisms, when every object is a
finite sum of objects of a family without morphisms but the scalars.

* `FurtherProofs.CatC.IsSimpleBasis s`: the family `s` is of this kind.
-/

open CategoryTheory

universe v u w

namespace FurtherProofs.CatC

/-- A family of objects of which every object is a finite sum, whose endomorphisms are scalars and
which has no other morphisms. -/
structure IsSimpleBasis {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {σ : Type w}
    (s : σ → C) : Prop where
  /-- The objects are not zero. -/
  id_ne_zero : ∀ r, 𝟙 (s r) ≠ 0
  /-- Their endomorphisms are scalars. -/
  exists_smul : ∀ r (f : s r ⟶ s r), ∃ z : ℂ, f = z • 𝟙 (s r)
  /-- There are no morphisms between different ones. -/
  eq_zero : ∀ r r', r ≠ r' → ∀ f : s r ⟶ s r', f = 0
  /-- Every object is a finite sum of them. -/
  exists_sum : ∀ x : C, ∃ (n : ℕ) (t : Fin n → σ) (i : ∀ k, s (t k) ⟶ x) (p : ∀ k, x ⟶ s (t k)),
    (∀ k, i k ≫ p k = 𝟙 _) ∧ (∀ k l, k ≠ l → i k ≫ p l = 0) ∧ ∑ k, p k ≫ i k = 𝟙 x

end FurtherProofs.CatC
