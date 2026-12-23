/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.GFusion

/-!
# Representative families of simple objects

## Main results

* `TensorCat.Grading.IsRepresentativeSimples.injective`
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

/-- Different members of a representative family of simple objects are different objects. -/
theorem TensorCat.Grading.IsRepresentativeSimples.injective {k : Type w} [Field k] {G : Type w'}
    [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {γ : Grading G C} {g : G} {m : ℕ} {S : Fin m → C} (h : γ.IsRepresentativeSimples k g S) :
    Function.Injective S := fun i j e => by
  by_contra hne
  refine id_ne_zero_of_end_bijective (h.end_scalar i) ?_
  rw [show 𝟙 (S i) = eqToHom e ≫ eqToHom e.symm by simp, h.eq_zero i j hne (eqToHom e),
    Limits.zero_comp]
