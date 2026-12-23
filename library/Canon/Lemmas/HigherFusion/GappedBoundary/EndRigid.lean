/-
Adjunctions between endomorphisms of an object of a bicategory are exact pairings.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Rigidity of the endomorphisms of an object of a bicategory

The endomorphisms of an object `a` of a bicategory form a monoidal category under composition.
An adjunction between two of them is an exact pairing, so when every endomorphism of `a` has a
left and a right adjoint this monoidal category is rigid. Applied to the bicategory of morphisms
from the unit to the value of a fully dualizable object, this is the rigidity of the monoidal
category of endomorphisms of a boundary condition.

* `HigherFusion.exactPairingOfAdjunction`: an adjunction `f ⊣ g` of endomorphisms as an exact
  pairing.
* `HigherFusion.nonempty_rigidCategory_endMonoidal`: adjoints on both sides for all endomorphisms
  give a rigid structure.
-/

namespace HigherFusion

open CategoryTheory Bicategory MonoidalCategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- An adjunction between two endomorphisms of an object is an exact pairing in the monoidal
category of its endomorphisms: the coevaluation is the unit and the evaluation the counit. -/
@[instance_reducible]
def exactPairingOfAdjunction {f g : a ⟶ a} (adj : f ⊣ g) : ExactPairing f g where
  coevaluation' := adj.unit
  evaluation' := adj.counit
  coevaluation_evaluation' := by
    have h := adj.right_triangle
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Category.id_comp, Bicategory.id_whiskerRight] at h
    exact h
  evaluation_coevaluation' := by
    have h := adj.left_triangle
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
      Bicategory.id_whiskerRight] at h
    exact h

/-- An endomorphism with a right adjoint has a right dual. -/
theorem nonempty_hasRightDual_of_isLeftAdjoint {f : a ⟶ a} (h : Bicategory.IsLeftAdjoint f) :
    Nonempty (HasRightDual f) :=
  ⟨{ rightDual := Bicategory.rightAdjoint f
     exact := exactPairingOfAdjunction (Bicategory.Adjunction.ofIsLeftAdjoint f) }⟩

/-- An endomorphism with a left adjoint has a left dual. -/
theorem nonempty_hasLeftDual_of_isRightAdjoint {f : a ⟶ a} (h : Bicategory.IsRightAdjoint f) :
    Nonempty (HasLeftDual f) :=
  ⟨{ leftDual := Bicategory.leftAdjoint f
     exact := exactPairingOfAdjunction (Bicategory.Adjunction.ofIsRightAdjoint f) }⟩

/-- The endomorphisms of an object form a rigid monoidal category when each of them has a left
and a right adjoint. -/
theorem nonempty_rigidCategory_endMonoidal
    (hl : ∀ f : a ⟶ a, Bicategory.IsLeftAdjoint f)
    (hr : ∀ f : a ⟶ a, Bicategory.IsRightAdjoint f) :
    Nonempty (RigidCategory (a ⟶ a)) :=
  ⟨{ rightDual := fun f => Classical.choice (nonempty_hasRightDual_of_isLeftAdjoint (hl f))
     leftDual := fun f => Classical.choice (nonempty_hasLeftDual_of_isRightAdjoint (hr f)) }⟩

/-- The endomorphisms of an object form a rigid monoidal category when each of them has adjoints
on both sides, stated with adjunctions. -/
theorem nonempty_rigidCategory_endMonoidal_of_adjunctions
    (h : ∀ f : a ⟶ a, (∃ g : a ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : a ⟶ a, Nonempty (f ⊣ g)) :
    Nonempty (RigidCategory (a ⟶ a)) :=
  nonempty_rigidCategory_endMonoidal
    (fun f => let ⟨_, ⟨adj⟩⟩ := (h f).2; Bicategory.IsLeftAdjoint.mk adj)
    (fun f => let ⟨_, ⟨adj⟩⟩ := (h f).1; Bicategory.IsRightAdjoint.mk adj)

end HigherFusion
