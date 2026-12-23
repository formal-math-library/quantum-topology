/-
Positive morphisms and inner products of morphisms in unitary fusion categories.
-/
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Lemmas.TensorCat.CStar.OfPositive
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive
import Canon.Published3.TensorCat.HomCore
import Canon.Published3.TensorCat.PositiveEnd

/-!
# Positivity in unitary fusion categories

Some proofs take the dagger of a fusion category as a unitary structure, and call it positive
definite when its forms on the morphisms out of simple objects are positive.  This holds exactly if
the dagger is C*-positive in the official sense.  The inner products of morphisms are the official
ones, and the positive endomorphisms of the proofs are the official ones that are invertible.

## Main results

* `Published3.Links.PositiveForms.homInner_eq`: inner products of morphisms.
* `Published3.Links.PositiveForms.isPositiveDefinite_iff`: positivity of the dagger.
* `Published3.Links.PositiveForms.homCore_eq`: spaces of morphisms.
* `Published3.Links.PositiveForms.isPositiveEnd_iff`: positive endomorphisms.
-/

universe v u

open CategoryTheory TensorCat

namespace Published3.Links.PositiveForms

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [Canon.IsFusionCategory ℂ C]
  (U : Canon.MonoidalUnitaryStructure C)

/-- **Inner products of morphisms** out of a simple object are the official ones. -/
theorem homInner_eq {S X : C} [Simple S] (hS : Function.Bijective (algebraMap ℂ (End S)))
    (f g : S ⟶ X) :
    letI := UnitaryFusion.daggerCategory U
    U.homInner f g = Published3.homInner hS f g :=
  letI := UnitaryFusion.daggerCategory U
  (homInner_eq_iff.2 (U.homInner_smul_id f g)).symm

/-- **Positivity of the dagger.**  The forms on the morphisms out of simple objects are positive
definite exactly if the dagger is C*-positive. -/
theorem isPositiveDefinite_iff :
    letI := UnitaryFusion.daggerCategory U
    U.IsPositiveDefinite ↔ IsCStarPositive C := by
  let _ := UnitaryFusion.daggerCategory U
  have := IsFusion.of_otherFusionCategory ℂ C
  constructor
  · intro hU
    refine isCStarPositive_of_forall_simple_nonneg U.eq_zero_of_dagger_comp_self fun S _ Y u => ?_
    by_cases hu : u = 0
    · subst hu
      exact (daggerInner_re_eq_of_comp_dagger_self (r := 0) (by simp)).ge
    · exact (hU S Y u _ (comp_dagger_self_eq_re_smul u) hu).le
  · intro h S X _ f r hr hf
    obtain ⟨g, hg⟩ := h f
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, g = c • 𝟙 S := ⟨_, (Canon.endScalar_smul_id g).symm⟩
    have h1 : r = (Complex.normSq c : ℂ) := by
      refine smul_id_injective ℂ (id_nonzero S) (hr.symm.trans (hg.trans ?_))
      rw [TensorCat.DaggerCategory.dagger_smul, TensorCat.DaggerCategory.dagger_id,
        Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Complex.mul_conj]
    rw [h1, Complex.ofReal_re]
    refine (Complex.normSq_nonneg c).lt_of_ne fun h0 => hf ?_
    rw [h1, ← h0, Complex.ofReal_zero, zero_smul] at hr
    have h2 := U.eq_zero_of_dagger_comp_self (U.dagger f) (by rwa [U.dagger_dagger])
    rw [← U.dagger_dagger f, h2, U.dagger_zero']

/-- A fusion category with a positive definite dagger is a C*-category. -/
theorem isCStarCategory (hU : U.IsPositiveDefinite) :
    letI := UnitaryFusion.daggerCategory U
    IsCStarCategory C := by
  let _ := UnitaryFusion.daggerCategory U
  have := IsFusion.of_otherFusionCategory ℂ C
  have : IsCStarCat C := ⟨U.eq_zero_of_dagger_comp_self, (isPositiveDefinite_iff U).1 hU⟩
  exact (IsSemisimpleCStarCategory.of_isCStarCat C).toIsCStarCategory

/-- **Spaces of morphisms** out of a simple object have the official inner product. -/
theorem homCore_eq (hU : U.IsPositiveDefinite) {S : C} [Simple S]
    (hS : Function.Bijective (algebraMap ℂ (End S))) (X : C) :
    letI := UnitaryFusion.daggerCategory U
    haveI := isCStarCategory U hU
    U.homCore hU S X = Published3.homCore hS X := by
  let _ := UnitaryFusion.daggerCategory U
  have := isCStarCategory U hU
  have key : ∀ A B : InnerProductSpace.Core ℂ (S ⟶ X),
      (∀ f g, A.inner f g = B.inner f g) → A = B := by
    rintro ⟨⟨⟨a⟩, _, _, _, _⟩, _⟩ ⟨⟨⟨b⟩, _, _, _, _⟩, _⟩ h
    obtain rfl : a = b := funext fun f => funext (h f)
    rfl
  exact key _ _ fun f g => homInner_eq U hS f g

/-- **Positive endomorphisms** of the proofs are the official ones that are invertible. -/
theorem isPositiveEnd_iff (hU : U.IsPositiveDefinite) {X : C} (a : X ⟶ X) :
    letI := UnitaryFusion.daggerCategory U
    U.IsPositiveEnd a ↔ IsPositiveEnd a ∧ IsIso a := by
  let _ := UnitaryFusion.daggerCategory U
  constructor
  · intro ha
    obtain ⟨s, hs, rfl⟩ := U.exists_sqrt hU ha
    exact ⟨⟨s, congrArg (s ≫ ·) hs.1.symm⟩, U.isIso_of_isPositiveEnd hU ha⟩
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine U.isPositiveEnd_comp_dagger hU g fun S f hf => ?_
    rw [← cancel_mono (g ≫ DaggerCategory.dagger g), reassoc_of% hf, Limits.zero_comp,
      Limits.zero_comp]

end Published3.Links.PositiveForms
