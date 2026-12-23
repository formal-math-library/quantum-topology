/-
Retracts of objects with duals in a finite semisimple linear Gray monoid have duals.
-/
import Canon.CategoryTheory.Monoidal.MulOpposite
import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.HigherFusion.FusionTwo.RetractPairing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Classes

/-!
# Retracts of objects with duals

A linear Gray monoid whose 2-category is finite semisimple is rigid if the identity of every object
is a retract of a composite through an object with duals.

## Main results

* `FurtherProofs.MultifusionClassification.hasDuals_of_retracts`: the statement.
-/

universe u

open CategoryTheory Bicategory HigherFusion StatementNotions ShortProofs.WeakEquivalence

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

/-- A strict linear 2-functor is linear as a pseudofunctor. -/
theorem locallyLinear_toPseudofunctor {B C : LinearTwoCat.{u, u} k} {f : B → C}
    (F : LinearTwoFun B C f) : (toPseudofunctor F).LocallyLinear k :=
  ⟨fun {a b _ _} _ _ => (F.linear a b).1.map_add,
    fun {a b _ _} r θ => (F.linear a b).2.map_smul θ r⟩

/-- **A finite semisimple linear Gray monoid in which every object is a retract of one with duals is
rigid.** -/
theorem hasDuals_of_retracts [IsAlgClosed k] [CharZero k] {D : LinearGrayCat.{u, u} k (Fin 1)}
    (hD : IsFiniteSemisimpleTwoCategory (D.hom 0 0).Obj k)
    (h : ∀ y : D.hom 0 0, ∃ (x : D.hom 0 0) (l : y ⟶ x) (r : x ⟶ y),
      Nonempty (Retract (𝟙 y) (l ≫ r)) ∧ (∃ z, D.IsDualPair x z) ∧ ∃ z, D.IsDualPair z x) :
    D.HasDuals := by
  intro i j y
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  obtain ⟨x, l, r, ⟨s⟩, ⟨z, hz⟩, z', hz'⟩ := h y
  constructor
  · let := monoidalClasses D 0
    obtain ⟨R, hR⟩ := exists_exactPairing_of_retract hD
      (fun X => ⟨toPseudofunctor (D.right X), locallyLinear_toPseudofunctor _,
        fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩)
      l r s ⟨_, (isDualPair_iff D).1 hz⟩
    exact ⟨R.as, (isDualPair_iff D).2 hR⟩
  · let M := monoidalClasses D 0
    let := MonoidalCategory.mulOpposite (HomotopyOneCategory (D.hom 0 0))
    obtain ⟨P⟩ := (isDualPair_iff D).1 hz'
    obtain ⟨R, ⟨Q⟩⟩ := exists_exactPairing_of_retract hD
      (fun X => ⟨toPseudofunctor (D.left X), locallyLinear_toPseudofunctor _,
        fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩)
      l r s ⟨_, ⟨⟨P.coevaluation', P.evaluation', P.evaluation_coevaluation',
        P.coevaluation_evaluation'⟩⟩⟩
    exact ⟨R.as, (isDualPair_iff D).2 ⟨@ExactPairing.mk _ _ M _ _ Q.coevaluation' Q.evaluation'
      Q.evaluation_coevaluation' Q.coevaluation_evaluation'⟩⟩

end FurtherProofs.MultifusionClassification
