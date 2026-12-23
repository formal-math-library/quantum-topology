/-
Graded vector spaces as representations of a diagonalisable group, with the plain symmetry.
-/
import Canon.ClassicalLanglands.Representation.Character
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.GradedEquivalence.Monoidal

/-!
# Finite-dimensional graded vector spaces and representations of a diagonalisable group

For an additive commutative monoid `X`, the equivalence `FDComod.ofFamily` of the
finite-dimensional `X`-graded vector spaces with the comodules of `k[X]` is symmetric monoidal for
the plain symmetries, takes the one-dimensional space in degree `χ` to the representation of
character `χ`, and turns the forgetting of the grading into the forgetting of the coaction.

## Main definitions

* `LanglandsSatake.gradedRepBraided`: the braided structure of `FDComod.ofFamily`.
* `LanglandsSatake.gradedRepEquivalence`: the equivalence.
* `LanglandsSatake.gradedRepCharacterIso`: its value on a character.
* `LanglandsSatake.gradedRepForgetIso`: its compatibility with the forgetful functors.
-/

open CategoryTheory DirectSum MonoidalCategory
open LanglandsStatement (IsFiniteFamily FinGradedVec)
open scoped TensorProduct

attribute [local instance] Classical.propDecidable

universe u

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Type u} [AddCommMonoid X]

/-- The comodule of a graded vector space, as a braided monoidal functor. -/
@[implicit_reducible]
def gradedRepBraided : (FDComod.ofFamily k X).Braided where
  braided A B := FDComod.ofFamily_map_braiding A B

/-- Graded vector spaces of finite dimension are the representations of the diagonalisable group
with character monoid `X`. -/
def gradedRepEquivalence : FinGradedVec k X ≌ FDComod k (AddMonoidAlgebra k X) :=
  haveI := FDComod.ofFamily.isEquivalence k X
  (FDComod.ofFamily k X).asEquivalence

/-- The degree `χ` part of the character `χ` is the ground field. -/
def characterSelfEquiv (χ : X) : (FinGradedVec.character (k := k) χ).obj χ ≃ₗ[k] k :=
  (GradedObject.singleObjApplyIso χ (𝟙_ (ModuleCat.{u} k))).toLinearEquiv

/-- The character `χ` vanishes in every other degree. -/
theorem subsingleton_character_apply {χ ψ : X} (h : ψ ≠ χ) :
    Subsingleton ((FinGradedVec.character (k := k) χ).obj ψ) :=
  ModuleCat.subsingleton_of_isZero
    (GradedObject.isInitialSingleObjApply χ (𝟙_ (ModuleCat.{u} k)) ψ h).isZero

/-- The direct sum of the parts of a character is the ground field. -/
def characterSumEquiv (χ : X) : (⨁ ψ, (FinGradedVec.character (k := k) χ).obj ψ) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    ((characterSelfEquiv χ).toLinearMap ∘ₗ
      component k X (fun ψ => (FinGradedVec.character (k := k) χ).obj ψ) χ)
    (lof k X (fun ψ => (FinGradedVec.character (k := k) χ).obj ψ) χ ∘ₗ
      (characterSelfEquiv χ).symm.toLinearMap)
    (LinearMap.ext fun c => by simp [component.lof_self])
    (linearMap_ext k fun ψ => LinearMap.ext fun a => by
      by_cases h : ψ = χ
      · subst h
        simp [component.lof_self]
      · have := subsingleton_character_apply (k := k) h
        rw [Subsingleton.elim a 0, map_zero, map_zero])

/-- The one-dimensional space in degree `χ` gives the representation of character `χ`. -/
def gradedRepCharacterIso (χ : X) :
    (FDComod.ofFamily k X).obj (FinGradedVec.character χ) ≅ FDComod.character k χ :=
  FDComod.isoOfLinearEquiv (characterSumEquiv χ) <| linearMap_ext k fun ψ => LinearMap.ext fun a => by
    show (characterSumEquiv χ (lof k X _ ψ a)) ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) =
      (characterSumEquiv χ).toLinearMap.rTensor (AddMonoidAlgebra k X)
        (FDComod.familyCoact (FinGradedVec.character (k := k) χ).obj (lof k X _ ψ a))
    by_cases h : ψ = χ
    · subst h
      rw [FDComod.familyCoact_lof, LinearMap.rTensor_tmul]
      rfl
    · have := subsingleton_character_apply (k := k) h
      rw [Subsingleton.elim a 0]
      simp only [map_zero, TensorProduct.zero_tmul]

/-- Forgetting the grading is forgetting the coaction. -/
def gradedRepForgetIso :
    (FinGradedVec.forgetGrading : FinGradedVec k X ⥤ ModuleCat.{u} k) ≅
      FDComod.ofFamily k X ⋙ FDComod.forgetModule :=
  NatIso.ofComponents (fun _ => ModuleCat.coprodIsoDirectSum _) fun f =>
    FDComod.coprodIsoDirectSum_hom_naturality f

end LanglandsSatake

end
