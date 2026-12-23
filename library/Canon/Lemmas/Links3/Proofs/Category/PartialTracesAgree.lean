/-
Objects for which the two partial traces agree.
-/
import Canon.Other.Proofs.Category.AmbidextrousObject
import Canon.TensorCat.PartialTrace

/-!
# Objects for which the two partial traces agree

The partial traces of a pivotal category are the official ones, for the natural isomorphism from the
identity to the double dual which the pivotal structure gives.  So the condition
`Canon.PartialTracesAgree J` says that the two official partial traces of every endomorphism of
`J ⊗ J` are equal.

## Main results

* `Published3.Links.PartialTracesAgree.leftPartialTrace_eq`,
  `Published3.Links.PartialTracesAgree.rightPartialTrace_eq`: the partial traces.
* `Published3.Links.PartialTracesAgree.partialTracesAgree_iff`: the condition.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.PartialTracesAgree

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [P : Canon.PivotalCategory C]

variable (C) in
/-- The natural isomorphism from the identity to the double dual of a pivotal structure. -/
def pivotalNatIso : 𝟭 C ≅ doubleDualFunctor C :=
  NatIso.ofComponents P.pivotalIso P.pivotalIso_naturality

/-- The partial trace which closes up the first factor. -/
theorem leftPartialTrace_eq {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    Canon.leftPartialTrace X f = partialTraceMinus (pivotalNatIso C) f := by
  rw [Canon.leftPartialTrace, Canon.pivotalCoevaluation, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc]
  rfl

/-- The partial trace which closes up the second factor. -/
theorem rightPartialTrace_eq {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    Canon.rightPartialTrace Y f = partialTracePlus (pivotalNatIso C) f := by
  rw [Canon.rightPartialTrace, Canon.pivotalEvaluation, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rfl

/-- **Closing up either factor**: the condition of the proofs on an object `J` says that the two
official partial traces of every endomorphism of `J ⊗ J` are equal. -/
theorem partialTracesAgree_iff (J : C) : Canon.PartialTracesAgree J ↔
    ∀ f : J ⊗ J ⟶ J ⊗ J,
      partialTraceMinus (pivotalNatIso C) f = partialTracePlus (pivotalNatIso C) f :=
  forall_congr' fun f => by rw [leftPartialTrace_eq, rightPartialTrace_eq]

end Published3.Links.PartialTracesAgree
