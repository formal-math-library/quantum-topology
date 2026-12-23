/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# The central fibre of a family

A family for `A, B` has classes `W` which restrict bijectively to the cohomology of its central
fibre `N` and to the tensor product of the cohomologies at a fibre with two points. If a map
`N ⟶ A ⊗ B` carries the first restriction to the image of the second, it is invertible.

## Main results

* `LanglandsSatake.isIso_of_family`: the central fibre is the product.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.ReflectsIsomorphisms] {A B N : C}
  {W : Type*} [AddCommGroup W] [Module k W]

/-- **The central fibre is the product.** A map from the central fibre that carries the
restriction there to the image of the bijective restriction at a fibre with two points is
invertible. -/
theorem isIso_of_family (f : N ⟶ A ⊗ B) (r : W ≃ₗ[k] F.obj N)
    (R : W ≃ₗ[k] (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (hf : ∀ ξ, (F.map f).hom (r ξ) = (Functor.LaxMonoidal.μ F A B).hom (R ξ)) : IsIso f := by
  have hμ : Function.Bijective (Functor.LaxMonoidal.μ F A B).hom :=
    ConcreteCategory.bijective_of_isIso _
  have : IsIso (F.map f) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h : ((F.map f).hom : F.obj N → F.obj (A ⊗ B)) =
        (Functor.LaxMonoidal.μ F A B).hom ∘ R ∘ r.symm :=
      funext fun z => by simpa using hf (r.symm z)
    exact h ▸ hμ.comp (R.bijective.comp r.symm.bijective)
  exact isIso_of_reflects_iso f F

end LanglandsSatake
