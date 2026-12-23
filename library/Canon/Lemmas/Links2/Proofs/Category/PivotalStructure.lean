import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.BridgePivotalComparison
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace

/-!
# Pivotal and spherical categories: the proofs' version and the official one

The proofs define a pivotal structure on the right duals `Xᘁ` of a monoidal category, the official
version on the left duals `ᘁX`. A right rigid category with a pivotal structure has left duals too:
the right dual of an object is also a left dual of it. In every category with both kinds of duals,
whichever are chosen, the two notions of a pivotal structure correspond one to one. Under this
correspondence the traces agree, and so do sphericity and the notions of an additive and of a
nondegenerate spherical category.

The proofs call the trace that closes the strand on the right simply the trace, and the one that
closes it on the left the right trace. The official names say on which side the strand is closed.

## Main results

* `leftRigid`: the left duals of a right rigid category with a pivotal structure.
* `pivotalEquiv`: the two notions of a pivotal structure correspond one to one.
* `catTrace_eq_rightTrace`, `rightCatTrace_eq_leftTrace`: the traces agree.
* `isSpherical_iff`, `isAdditiveSpherical_iff`, `isNondegenerateSpherical_iff`: the three notions of
  a spherical category agree.
-/

open CategoryTheory MonoidalCategory PivotalCategory

namespace Published2.Links.Category

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In a category with a pivotal structure on the right duals, the right dual of an object is also
a left dual of it. -/
@[instance_reducible]
def leftRigid (P : Canon.PivotalCategory C) : LeftRigidCategory C where
  leftDual X := { leftDual := Xᘁ, exact := exactPairingCongrRight (P.pivotalIso X) }

/-- The pivotal structure of the proofs as a structure of the library on right duals. -/
private def toStructure (P : Canon.PivotalCategory C) : PivotalStructure C where
  iso := P.pivotalIso
  naturality := P.pivotalIso_naturality
  tensor := P.pivotalIso_tensor

variable [LeftRigidCategory C]

variable (C) in
/-- The pivotal structures of the proofs, on right duals, correspond one to one to the official
ones, on left duals, in every category with both kinds of duals. -/
def pivotalEquiv : Canon.PivotalCategory C ≃ CategoryTheory.PivotalCategory C :=
  Equiv.trans
    { toFun := toStructure
      invFun := fun φ =>
        { pivotalIso := φ.iso
          pivotalIso_naturality := φ.naturality
          pivotalIso_tensor := φ.tensor }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    PivotalStructure.equivPivotalCategory

omit [RightRigidCategory C] [LeftRigidCategory C] in
/-- The coevaluations of two left duals of one object correspond under the isomorphism between
them. -/
private theorem coevaluation_leftDualIso_inv {X₁ X₂ Y : C} (p : ExactPairing X₁ Y)
    (q : ExactPairing X₂ Y) :
    @ExactPairing.coevaluation _ _ _ X₂ Y q ≫ (leftDualIso p q).inv ▷ Y =
      @ExactPairing.coevaluation _ _ _ X₁ Y p := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ Y Y ⟨X₁⟩ ⟨X₂⟩ (𝟙 Y)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

section Traces

variable [P : Canon.PivotalCategory C] {X : C} (f : X ⟶ X)

/-- The trace of the proofs is the official trace that closes the strand on the right. -/
theorem catTrace_eq_rightTrace :
    Canon.catTrace f = @PivotalCategory.rightTrace C _ _ _ (pivotalEquiv C P) X f := by
  let φ := toStructure P
  let θ := φ.leftRightDualIso X
  have h : η_ (ᘁ(ᘁX) : C) (ᘁX : C) ≫ (φ.pivotLeft X).inv ▷ (ᘁX : C) =
      η_ X (Xᘁ : C) ≫ X ◁ θ.inv := coevaluation_leftDualIso_inv _ _
  calc Canon.catTrace f
      = η_ X (Xᘁ : C) ≫ X ◁ θ.inv ≫ f ▷ (ᘁX : C) ≫ X ◁ θ.hom ≫ (φ.iso X).hom ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ)ᘁ : C) := by
        rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc]
        rfl
    _ = η_ (ᘁ(ᘁX) : C) (ᘁX : C) ≫ ((φ.pivotLeft X).inv ≫ f) ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
        rw [φ.whisker_leftRightDualIso_ev, comp_whiskerRight_assoc, reassoc_of% h]

/-- The right trace of the proofs is the official trace that closes the strand on the left. -/
theorem rightCatTrace_eq_leftTrace :
    Canon.rightCatTrace f = @PivotalCategory.leftTrace C _ _ _ (pivotalEquiv C P) X f := by
  let φ := toStructure P
  let θ := φ.leftRightDualIso X
  have h : η_ (Xᘁ : C) ((Xᘁ)ᘁ : C) ≫ (Xᘁ : C) ◁ (φ.iso X).inv ≫ θ.inv ▷ X = η_ (ᘁX : C) X := by
    have h := coevaluation_leftDualIso_inv (inferInstance : ExactPairing (ᘁX : C) X)
      (exactPairingCongrRight (X := (Xᘁ : C)) (φ.iso X))
    exact (Category.assoc _ _ _).symm.trans h
  calc Canon.rightCatTrace f
      = η_ (Xᘁ : C) ((Xᘁ)ᘁ : C) ≫ (Xᘁ : C) ◁ (φ.iso X).inv ≫ θ.inv ▷ X ≫ (ᘁX : C) ◁ f ≫
          θ.hom ▷ X ≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
          Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
    _ = η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ (f ≫ (φ.pivotLeft X).hom) ≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C) := by
        rw [← φ.whisker_pivotLeft_ev, MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% h]

end Traces

/-- The two notions of a spherical category agree. -/
theorem isSpherical_iff [P : Canon.PivotalCategory C] :
    Canon.IsSpherical C ↔ @PivotalCategory.IsSpherical C _ _ _ (pivotalEquiv C P) := by
  refine ⟨fun h => @PivotalCategory.IsSpherical.mk C _ _ _ (pivotalEquiv C P) fun f => ?_,
    fun h => ⟨fun f => ?_⟩⟩
  · rw [← catTrace_eq_rightTrace, ← rightCatTrace_eq_leftTrace, h.trace_eq]
  · rw [catTrace_eq_rightTrace, rightCatTrace_eq_leftTrace, h.leftTrace_eq_rightTrace]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [P : Canon.PivotalCategory C]

/-- The two notions of an additive spherical category over a field agree. -/
theorem isAdditiveSpherical_iff :
    Canon.IsAdditiveSpherical k C ↔
      @PivotalCategory.IsAdditiveSpherical C _ _ _ (pivotalEquiv C P) k _ _ _ _ _ :=
  ⟨fun h => @PivotalCategory.IsAdditiveSpherical.mk C _ _ _ (pivotalEquiv C P) k _ _ _ _ _
      (isSpherical_iff.1 h.toIsSpherical) h.unit_bijective h.finiteDimensional,
    fun h =>
      { trace_eq := (isSpherical_iff.2 h.toIsSpherical).trace_eq
        finiteDimensional := h.finiteDimensional_hom
        unit_bijective := h.bijective_smul_id }⟩

/-- A category is a nondegenerate spherical category in the official sense exactly if it is an
additive spherical category and nondegenerate in the sense of the proofs. -/
theorem isNondegenerateSpherical_iff :
    Canon.IsAdditiveSpherical k C ∧ Canon.IsNondegenerateSpherical C ↔
      @PivotalCategory.IsNondegenerateSpherical C _ _ _ (pivotalEquiv C P) k _ _ _ _ _ := by
  have e {X Y : C} (h : Canon.IsSpherical C) (f : X ⟶ Y) (g : Y ⟶ X) :
      Canon.catTrace (g ≫ f) = @PivotalCategory.leftTrace C _ _ _ (pivotalEquiv C P) X (f ≫ g) := by
    rw [← rightCatTrace_eq_leftTrace, ← h.trace_eq, Canon.catTrace_comp_comm]
  constructor
  · rintro ⟨ha, hn⟩
    refine @PivotalCategory.IsNondegenerateSpherical.mk C _ _ _ (pivotalEquiv C P) k _ _ _ _ _
      (isAdditiveSpherical_iff.1 ha) fun X Y => ⟨fun f hf => hn f fun g => ?_,
        fun g hg => hn g fun f => ?_⟩
    · exact (e ha.toIsSpherical f g).trans (hf g)
    · exact (Canon.catTrace_comp_comm f g).trans ((e ha.toIsSpherical f g).trans (hg f))
  · intro h
    have ha := isAdditiveSpherical_iff.2 h.toIsAdditiveSpherical
    exact ⟨ha, fun X Y f hf => (h.nondegenerate X Y).1 f fun g =>
      (e ha.toIsSpherical f g).symm.trans (hf g)⟩

end Linear

end Published2.Links.Category
