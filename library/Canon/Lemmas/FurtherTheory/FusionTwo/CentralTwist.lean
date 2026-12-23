import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.FurtherTheory.FusionTwo.LinearisedCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.LinearEndModels
import Canon.Lemmas.HigherFusion.FusionTwo.TrivialAction

/-!
# A central transformation of all endofunctors

In the 2-category with one object, whose 1-cells are the elements of a group of two elements, two
isomorphic 1-cells are equal. The nontrivial element is a transformation of every linear endofunctor
to itself, natural in the endofunctor. Following the associator or a unitor of composition by it
gives another natural equivalence between the same composites, for which the pentagon or a triangle
has no filling.

## Main definitions

* `FurtherTheory.CentralTwist.loopModule`: the 2-category, with the trivial action.
* `FurtherTheory.CentralTwist.twist`: the transformation.

## Main statements

* `FurtherTheory.CentralTwist.exists_isEmpty_pentagonator`: an associator without a pentagonator.
* `FurtherTheory.CentralTwist.exists_isEmpty_twoUnitors_left`,
  `FurtherTheory.CentralTwist.exists_isEmpty_twoUnitors_right`: unitors without 2-unitors.
-/

universe w v u

open CategoryTheory Bicategory
open HigherFusion HigherFusion.Linearisation CategoryTheory.Linearisation
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherTheory.CentralTwist

attribute [local instance] LinearEndModels.fact_prime_two LinearEndModels.subsingleton_units_two
  HigherFusion.Linearisation.isIso_bicategoricalComp

/-- The group with two elements. -/
abbrev Two := Multiplicative (ZMod 2)

/-- The element of the group that is not the unit. -/
abbrev flip : Two := Multiplicative.ofAdd 1

/-- The 2-category with one object, the elements of the group with two elements as 1-cells, and the
scalars of the field with two elements as 2-cells. -/
abbrev Loops := CategoryTheory.Linearisation (ZMod 2) (SingleObj Two)

/-- The trivial action on it. -/
abbrev loopModule := trivialAction Loops

/-- Its linear endofunctors. -/
abbrev LoopEnd := LinearModuleEnd (ZMod 2) loopModule

/-- The composition of its linear endofunctors. -/
abbrev loopTensor := LinearModuleEnd.tensor (ZMod 2) loopModule

/-- The identity endofunctor. -/
def loopUnit : LoopEnd := ⟨ModuleTwoFunctor.id loopModule, isLinear_id (ZMod 2)⟩

/-- The component of a transformation as an element of the group. -/
def component {E F : LoopEnd} (θ : E ⟶ F) (m : Loops) : Two := (θ.hom.trans.app m).as

/-- The nontrivial element as a transformation of an endofunctor to itself. -/
def twist (F : LoopEnd) : F ⟶ F :=
  InducedBicategory.mkHom
    { trans := transOfNat (fun _ => flip) (fun _ => mul_comm (G := Two) _ _) fun _ => rfl
      comparison := fun _ _ => cellOfEq (mul_comm (G := Two) _ _)
      comparison_naturality := fun _ _ => eq_of_isIso _ _
      assoc_axiom := fun _ _ _ => eq_of_isIso _ _
      unit_axiom := fun _ => eq_of_isIso _ _ }

section Twist

variable {X : Type u} [Bicategory.{w, v} X] {P Q : X ⥤ᵖ LoopEnd}

/-- The twist of the values of a pseudofunctor. -/
def twistTrans (P : X ⥤ᵖ LoopEnd) : P ⟶ P where
  app x := twist (P.obj x)
  naturality f := LinearisedCells.isoOfEq (θ := P.map f ≫ twist _) (φ := twist _ ≫ P.map f)
    fun _ => mul_comm (G := Two) _ _
  naturality_naturality η := by
    refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => hom_ext ?_)
    show scalar ((P.map₂ η).hom.1.as.app m) * 1 = 1 * scalar ((P.map₂ η).hom.1.as.app m)
    rw [mul_one, one_mul]
  naturality_id _ := LinearisedCells.eq_of_isIso _ _
  naturality_comp _ _ := LinearisedCells.eq_of_isIso _ _

/-- The twist is its own inverse. -/
theorem twistTrans_isEquivalence (P : X ⥤ᵖ LoopEnd) : Bicategory.IsEquivalence (twistTrans P) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun x =>
    ⟨twist (P.obj x), ⟨LinearisedCells.isoOfEq fun _ => show (1 : Two) = flip * flip by decide⟩,
      ⟨LinearisedCells.isoOfEq fun _ => show flip * flip = (1 : Two) by decide⟩⟩

/-- An equivalence with trivial components can be replaced by one with nontrivial components. -/
theorem exists_equivalence_flip (e : Bicategory.Equivalence P Q)
    (he : ∀ x m, component (e.hom.app x) m = 1) :
    ∃ e' : Bicategory.Equivalence P Q, ∀ x m, component (e'.hom.app x) m = flip := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp (f := e.hom) (g := twistTrans Q)
    ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ (twistTrans_isEquivalence Q)
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, fun x m => ?_⟩
  show flip * component (e.hom.app x) m = flip
  rw [he, mul_one]

end Twist

variable (e : Bicategory.Equivalence (tensorLeftAssoc loopTensor) (tensorRightAssoc loopTensor))

/-- An associator of composition with trivial components can be replaced by an equivalence for which
the pentagon has no filling. -/
theorem exists_isEmpty_pentagonator (he : ∀ X m, component (e.hom.app X) m = 1) :
    ∃ e', IsEmpty (Pentagonator ⟨loopTensor, e'⟩) := by
  obtain ⟨e', h⟩ := exists_equivalence_flip e he
  refine ⟨e', ⟨fun P => ?_⟩⟩
  let I := loopUnit
  have key := LinearisedCells.component_eq (P.app I I I I) ⟨SingleObj.star Two⟩
  change component (e'.hom.app ((I, I), I)) _ * 1 *
      component (e'.hom.app ((I, loopTensor.obj (I, I)), I)) _ *
        (1 * component (e'.hom.app ((I, I), I)) _) =
    component (e'.hom.app ((I, I), loopTensor.obj (I, I))) _ *
      component (e'.hom.app ((loopTensor.obj (I, I), I), I)) _ at key
  simp only [h] at key
  exact absurd key (by decide)

section Unitors

variable
  (l : Bicategory.Equivalence
    ((Bicategory.Prod.sectR loopUnit LoopEnd).toPseudofunctor.comp loopTensor)
    (Pseudofunctor.id LoopEnd))
  (r : Bicategory.Equivalence
    ((Bicategory.Prod.sectL LoopEnd loopUnit).toPseudofunctor.comp loopTensor)
    (Pseudofunctor.id LoopEnd))

/-- The middle triangle at the unit relates the components of the unitors and of the associator. -/
theorem component_triangle (P : TwoUnitors (S := ⟨loopTensor, e⟩) ⟨loopUnit, l, r⟩) (m : Loops) :
    component (r.hom.app loopUnit) m =
      component (l.hom.app loopUnit) m * component (e.hom.app ((loopUnit, loopUnit), loopUnit)) m := by
  have key := LinearisedCells.component_eq (P.mu loopUnit loopUnit) m
  change (1 : Two) * component (r.hom.app loopUnit) m = component (l.hom.app loopUnit) m * 1 *
    component (e.hom.app ((loopUnit, loopUnit), loopUnit)) m at key
  rwa [one_mul, mul_one] at key

variable {e l r} (he : ∀ X m, component (e.hom.app X) m = 1)
  (hl : ∀ X m, component (l.hom.app X) m = 1) (hr : ∀ X m, component (r.hom.app X) m = 1)

include he hl hr

/-- A left unitor with trivial components can be replaced by an equivalence for which a triangle has
no filling. -/
theorem exists_isEmpty_twoUnitors_left :
    ∃ l', IsEmpty (TwoUnitors (S := ⟨loopTensor, e⟩) ⟨loopUnit, l', r⟩) := by
  obtain ⟨l', h⟩ := exists_equivalence_flip l hl
  refine ⟨l', ⟨fun P => ?_⟩⟩
  have key := component_triangle e l' r P ⟨SingleObj.star Two⟩
  rw [h, he, hr] at key
  exact absurd key (by decide)

/-- A right unitor with trivial components can be replaced by an equivalence for which a triangle has
no filling. -/
theorem exists_isEmpty_twoUnitors_right :
    ∃ r', IsEmpty (TwoUnitors (S := ⟨loopTensor, e⟩) ⟨loopUnit, l, r'⟩) := by
  obtain ⟨r', h⟩ := exists_equivalence_flip r hr
  refine ⟨r', ⟨fun P => ?_⟩⟩
  have key := component_triangle e l r' P ⟨SingleObj.star Two⟩
  rw [h, he, hl] at key
  exact absurd key (by decide)

end Unitors

end FurtherTheory.CentralTwist
