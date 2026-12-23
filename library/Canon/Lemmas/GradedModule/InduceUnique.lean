/-
Induction of graded modules is the left adjoint of restriction.
-/
import Canon.Lemmas.GradedModule.InduceFinite
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Induction as the left adjoint of restriction

## Main result

* `GradedModuleCatB.nonempty_iso_induce_iff`
-/

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

/-- **Induction is the left adjoint of restriction**: a functor from graded `A`-modules to graded
`B`-modules is induction along a homomorphism of graded algebras, up to isomorphism, exactly when
it is left adjoint to restriction. -/
theorem nonempty_iso_induce_iff (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
    {F : GradedModuleCatB 𝒜 ⥤ GradedModuleCatB ℬ} :
    Nonempty (F ≅ induce φ hφ) ↔ Nonempty (F ⊣ restrict φ hφ) :=
  ⟨fun ⟨e⟩ => ⟨(induceRestrictAdjunction φ hφ hk).ofNatIsoLeft e.symm⟩,
    fun ⟨h⟩ => ⟨h.leftAdjointUniq (induceRestrictAdjunction φ hφ hk)⟩⟩

end GradedModuleCatB
