import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory.ModuleTwoCategory
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Linear equivalences with 2-categories of module categories have inverses

A pseudofunctor into `Mod(A)` is an equivalence of linear 2-categories if and only if it is linear
on 2-morphisms and has a pseudofunctor in the other direction that is inverse to it up to
pseudonatural equivalence.

## Main results

* `FurtherTheory.isLinearEquivalenceToModuleTwoCategory_iff`
-/

universe w w' v' u' v u v₁ u₁

open CategoryTheory Bicategory

namespace FurtherTheory

/-- **Linear equivalences with `Mod(A)`** are the linear pseudofunctors with a quasi-inverse. -/
theorem isLinearEquivalenceToModuleTwoCategory_iff {k : Type w} [Field k] {B : Type u'}
    [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] {F : B ⥤ᵖ SemisimpleModuleCat.{v, u} k A} :
    IsLinearEquivalenceToModuleTwoCategory F ↔ F.IsLinear k ∧ F.IsEquivalence := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hl, he⟩ => ?_⟩
  · exact Pseudofunctor.IsBiequivalence.isEquivalence F ⟨h.2, h.3⟩
  · exact ⟨hl, he.isBiequivalence.1, he.isBiequivalence.2⟩

end FurtherTheory
