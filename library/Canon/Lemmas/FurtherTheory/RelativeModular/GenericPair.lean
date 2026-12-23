/-
The trivalent-ambidextrous pair of the simple objects of generic degree.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.Lemmas.Pivotal.DualFamily
import Canon.RelativeModular.Grading
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The pair of the simple objects of generic degree

In a graded pivotal category let `A` be the class of the simple objects of the degrees outside a
symmetric set, and `d` a function that is invariant under duality on `A` and respects the two
partial traces of the endomorphisms of `V ⊗ W`, for `V` and `W` in `A`. Then `(A, d)` is a
trivalent-ambidextrous pair.

## Main results

* `FurtherTheory.isTrivalentAmbidextrous_of_isGrading`: the pair `(A, d)`.
-/

open CategoryTheory MonoidalCategory
open scoped Pointwise

universe w₁ w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat ModifiedTrace RelativeModular

attribute [local instance] leftDualPairing

/-- The simple objects of the degrees outside a symmetric set `X` form a trivalent-ambidextrous pair
with a function that is invariant under duality and respects the two partial traces. -/
theorem isTrivalentAmbidextrous_of_isGrading {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k} {G : Type w₁}
    [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G} (hX : -X = X) (h𝒞 : IsGrading 𝒞)
    (hA : ∀ V, A V ↔ IsSimple k V ∧ ∃ g, g ∉ X ∧ 𝒞 g V)
    (hd : ∀ V, A V → d (Vᘁ : C) = d V)
    (h : ∀ V W : C, A V → A W → ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k),
      partialTracePlus pivotalNatIso f = a • 𝟙 V → partialTraceMinus pivotalNatIso f = b • 𝟙 W →
        d V * a = d W * b) : IsTrivalentAmbidextrous k A d := by
  have hs {V : C} (hV : A V) : IsSimple k V := ((hA V).1 hV).1
  refine IsPairwiseAmbidextrous.isTrivalentAmbidextrous
    { simple := hs
      dual_mem := fun {V} hV => ?_
      apply_dual := fun hV => hd _ hV
      ambidextrous := fun {V W} hV hW f => h V W hV hW f _ _ ?_ ?_ }
  · obtain ⟨-, g, hg, hgV⟩ := (hA V).1 hV
    refine (hA _).2 ⟨⟨smul_left_injective k
      (Pivotal.id_ne_zero_dual V (Vᘁ : C) (hs hV).id_ne_zero),
      fun f => (Pivotal.scalarEnd_dual V (Vᘁ : C) (fun f => ((hs hV).2 f).imp fun _ hc => hc.symm)
        f).imp fun _ hc => hc.symm⟩, -g, fun hg' => hg ?_, h𝒞.rightDual_mem hgV⟩
    rw [← hX]
    simpa using hg'
  · rw [partialTracePlus_eq_ptrRight]
    exact ((hs hV).endScalar_smul_id_eq _).symm
  · rw [partialTraceMinus_eq_ptrLeft]
    exact ((hs hW).endScalar_smul_id_eq _).symm

end FurtherTheory
