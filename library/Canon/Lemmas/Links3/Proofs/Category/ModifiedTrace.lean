import Canon.CategoryTheory.Monoidal.Spherical.TraceIdeal
import Canon.Lemmas.SharedLemmasB.Proofs.PivotalLoops
import Canon.ModifiedTrace
import Canon.Other.Proofs.Category.ModifiedTrace

/-!
# Ideals of objects and modified traces

Some proofs use the ideals `Canon.IsObjectIdeal` and the modified traces `Canon.IsModifiedTrace`.
The ideals are the official ones. The modified traces are defined over right duals, the official
traces on an ideal over left duals. In a category with left and right duals the pivotal structures
of the two kinds correspond, the partial traces are then the same morphisms, and a family of linear
forms is a modified trace on an ideal exactly when it is the family of an official trace on it.

## Main results

* `Published3.Links.isObjectIdeal_iff`, `Published3.Links.isObjectIdeal_iff_isIdeal`: the ideals.
* `Published3.Links.ModifiedTraces.pivotalEquiv`: the pivotal structures over right duals and over
  left duals.
* `Published3.Links.ModifiedTraces.leftPartialTrace_eq`,
  `Published3.Links.ModifiedTraces.rightPartialTrace_eq`: the partial traces.
* `Published3.Links.ModifiedTraces.isModifiedTrace_iff`: the traces on an ideal.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

/-- **Ideals of objects.** In every monoidal category a class of objects is an ideal in the sense of
`Canon.IsObjectIdeal` exactly when it is one in the official sense. -/
theorem isObjectIdeal_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (I : ObjectProperty C) : Canon.IsObjectIdeal I ↔ ModifiedTrace.IsIdeal I :=
  ⟨fun h => ⟨⟨fun r hX => h.of_retract r hX⟩, fun _ Y hX =>
      ⟨h.tensor_right Y hX, h.tensor_left Y hX⟩⟩,
    fun h => ⟨fun r hX => h.1.of_retract r hX, fun W _ hX => (h.2 _ W hX).2,
      fun W _ hX => (h.2 _ W hX).1⟩⟩

/-- Ideals in the sense of `Canon.IsObjectIdeal` are also the official two-sided ideals, the classes
that are left ideals and right ideals. -/
theorem isObjectIdeal_iff_isIdeal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (I : ObjectProperty C) : Canon.IsObjectIdeal I ↔ I.IsIdeal :=
  ⟨fun h =>
    { of_retract := fun r hX => h.of_retract r hX
      tensor_left_mem := fun Y hX => h.tensor_left Y hX
      tensor_right_mem := fun Y hX => h.tensor_right Y hX },
    fun h => ⟨fun r hX => h.of_retract r hX, fun W _ hX => h.tensor_left_mem W hX,
      fun W _ hX => h.tensor_right_mem W hX⟩⟩

namespace ModifiedTraces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

variable (C) in
/-- In a category with left and right duals the pivotal structures `X ≅ Xᘁᘁ` of
`Canon.PivotalCategory` correspond to the official pivotal structures `X ≅ ᘁᘁX` on the left
duals. -/
def pivotalEquiv : Canon.PivotalCategory C ≃ CategoryTheory.PivotalCategory C :=
  Equiv.trans
    { toFun := fun P =>
        { iso := P.pivotalIso
          naturality := P.pivotalIso_naturality
          tensor := P.pivotalIso_tensor }
      invFun := fun P =>
        { pivotalIso := P.iso
          pivotalIso_naturality := P.naturality
          pivotalIso_tensor := P.tensor }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (PivotalStructure.equivPivotalCategory (C := C))

variable [P : Canon.PivotalCategory C]

/-- The left partial traces of corresponding pivotal structures are the same morphisms. -/
theorem leftPartialTrace_eq (W : C) {X Y : C} (f : W ⊗ X ⟶ W ⊗ Y) :
    letI := pivotalEquiv C P
    PivotalCategory.leftPartialTrace W f = Canon.leftPartialTrace W f := by
  let φ : PivotalStructure C := ⟨P.pivotalIso, P.pivotalIso_naturality, P.pivotalIso_tensor⟩
  let _ := φ.toPivotalCategory
  have h : (ᘁW : C) ◁ (PivotalCategory.pivot W).hom ≫ ε_ (ᘁ(ᘁW) : C) (ᘁW : C) =
      (φ.leftRightDualIso W).hom ▷ W ≫ ε_ W (Wᘁ : C) := φ.whisker_pivotLeft_ev W
  have h' : η_ (ᘁW : C) W ≫ (φ.leftRightDualIso W).hom ▷ W = Canon.pivotalCoevaluation W :=
    PivotalAgreement.leftDualIso_hom_coevaluation _ _
  change PivotalCategory.leftPartialTrace W f = _
  rw [PivotalCategory.leftPartialTrace, Canon.leftPartialTrace, h, ← h', comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc]

/-- The right partial traces of corresponding pivotal structures are the same morphisms. -/
theorem rightPartialTrace_eq (W : C) {X Y : C} (f : X ⊗ W ⟶ Y ⊗ W) :
    letI := pivotalEquiv C P
    PivotalCategory.rightPartialTrace W f = Canon.rightPartialTrace W f := by
  let φ : PivotalStructure C := ⟨P.pivotalIso, P.pivotalIso_naturality, P.pivotalIso_tensor⟩
  let _ := φ.toPivotalCategory
  have h : W ◁ (φ.leftRightDualIso W).hom ≫ Canon.pivotalEvaluation W = ε_ (ᘁW : C) W :=
    φ.whisker_leftRightDualIso_ev W
  have h' : (η_ (ᘁ(ᘁW) : C) (ᘁW : C) ≫ (PivotalCategory.pivot W).inv ▷ (ᘁW : C)) ≫
      W ◁ (φ.leftRightDualIso W).hom = η_ W (Wᘁ : C) := by
    have : η_ (ᘁ(ᘁW) : C) (ᘁW : C) ≫ (PivotalCategory.pivot W).inv ▷ (ᘁW : C) =
        η_ W (Wᘁ : C) ≫ W ◁ (φ.leftRightDualIso W).inv :=
      PivotalAgreement.leftDualIso_hom_coevaluation _ _
    rw [this, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  change PivotalCategory.rightPartialTrace W f = _
  rw [PivotalCategory.rightPartialTrace, Canon.rightPartialTrace, ← h, ← h']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

/-- **Modified traces.** Let `I` be an ideal of a `k`-linear category with left and right duals and
a pivotal structure. A family of linear forms `t_X : End X → k`, for the objects `X` of `I`, is a
modified trace in the sense of `Canon.IsModifiedTrace` exactly when it is the family of an official
trace on `I`, for the corresponding pivotal structure on the left duals. -/
theorem isModifiedTrace_iff (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
    (I : ObjectProperty C) [I.IsIdeal] (t : ∀ X : C, I X → ((X ⟶ X) →ₗ[k] k)) :
    letI := pivotalEquiv C P
    Canon.IsModifiedTrace k I t ↔ ∃ T : PivotalCategory.TraceOnIdeal k I, T.trace = t := by
  let _ := pivotalEquiv C P
  constructor
  · intro h
    exact ⟨⟨⟨t, fun hX Y f =>
          (h.left_partial hX _ f).trans (congrArg (t _ hX) (leftPartialTrace_eq Y f).symm),
        fun hU hV g h' => (h.cyclic hU hV g h').symm⟩,
      fun hX Y f =>
        (h.right_partial hX _ f).trans (congrArg (t _ hX) (rightPartialTrace_eq Y f).symm)⟩, rfl⟩
  · rintro ⟨T, rfl⟩
    exact
      { cyclic := fun hU hV g h => (T.trace_comp_comm hU hV g h).symm
        right_partial := fun hU _ f =>
          (T.trace_tensor_right hU _ f).trans (congrArg (T.trace _ hU) (rightPartialTrace_eq _ f))
        left_partial := fun hU _ f =>
          (T.trace_tensor_left hU _ f).trans (congrArg (T.trace _ hU) (leftPartialTrace_eq _ f)) }

end ModifiedTraces

end Published3.Links
