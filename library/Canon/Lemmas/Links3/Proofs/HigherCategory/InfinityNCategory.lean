/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidalHigherCategory
import Canon.Other.Proofs.HigherCategory.SegalSpace.FibrantSymmetricMonoidal

/-!
# Symmetric monoidal higher categories as bundled diagrams

Some proofs bundle a symmetric monoidal `(∞, n)`-category as a diagram of simplicial sets on
`Γ × (Δ^op)^n` with its properties.  The official notion is a property of a functor from Segal's
category `Γ` to `n`-uple simplicial spaces.  The bundled diagrams are exactly the functors with this
property.

## Main results

* `Published3.Links.InfinityNCategory.isSymmetricMonoidalComplete_iff_existsUnique`: the official
  functors are the diagrams of the bundled categories.
-/

universe u

open HigherCat HigherCat.Bridge Published3.Links.MonoidalHigherCategory

namespace Published3.Links.InfinityNCategory

open CategoryTheory

variable {n : ℕ}

/-- **Symmetric monoidal higher categories.**  A functor from Segal's category to `n`-uple
simplicial spaces is a symmetric monoidal complete `n`-fold Segal space exactly when it is the
diagram of a bundled symmetric monoidal `(∞, n)`-category, which is unique. -/
theorem isSymmetricMonoidalComplete_iff_existsUnique
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsSymmetricMonoidalComplete A ↔
      ∃! C : Canon.SymmetricMonoidalInfinityNCategory.{u} n, ofGammaSpace C.space = A := by
  have h : ∀ X : Canon.GammaSpace.{u} n, ofGammaSpace X = diagramEquiv X := fun X => rfl
  constructor
  · intro hA
    refine ⟨⟨diagramEquiv.symm A, (isSymmetricMonoidalComplete_iff _).2 ?_⟩, ?_, ?_⟩
    · rwa [h, Equiv.apply_symm_apply]
    · exact (h _).trans (Equiv.apply_symm_apply _ _)
    · rintro ⟨X, hX⟩ rfl
      simp [h]
  · rintro ⟨C, rfl, -⟩
    exact (isSymmetricMonoidalComplete_iff _).1 C.symmetricMonoidal

end Published3.Links.InfinityNCategory
