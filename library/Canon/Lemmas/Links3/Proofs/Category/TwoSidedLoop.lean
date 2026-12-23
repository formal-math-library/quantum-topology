import Canon.Bridge.Proofs.StateSum.Category
import Canon.Other.Proofs.Lemmas.Category.TwoSidedDual.Turn

/-!
# The loop of an endomorphism and the spherical trace

Some proofs use the scalar `Canon.TwoSidedDual.loopScalar` of the loop at an endomorphism of an
object `X`, for a chosen object `X'` that is a right and a left dual of `X`. The official trace
`StateSum.sphericalTrace` of a spherical category takes the right dual of `X` for `X'`, which is a
left dual by the pivotal structure. For these duals the loop is the trace. For other duals the loop
is the trace of the endomorphism followed by an automorphism of `X`, which compares the chosen duals
with the pivotal structure; so loop and trace agree exactly when the chosen duals give the same
isomorphism of `X` with its double dual as the pivotal structure.

## Main results

* `Published3.Links.TwoSidedLoop.loopScalar_eq_sphericalTrace`: the duals of the pivotal structure.
* `Published3.Links.TwoSidedLoop.loopScalar_eq_sphericalTrace_comp`: any chosen duals.
* `Published3.Links.TwoSidedLoop.forall_loopScalar_eq_iff`: the duals for which they agree.
-/

open CategoryTheory MonoidalCategory ExactPairing Canon.TwoSidedDual

universe w v u

namespace Published3.Links.TwoSidedLoop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In a pivotal category the right dual of an object `X` is a left dual of `X` as well, by the
isomorphism of `X` with its double dual. -/
@[reducible]
def pivotalPairing [PivotalCategoryB C] (X : C) : ExactPairing (Xᘁ : C) X :=
  exactPairingCongrRight (PivotalCategoryB.pivotalIso X)

/-- An object `X'` that is a right and a left dual of `X` gives an isomorphism of `X` with its
double dual: `X'` is the right dual of `X`, and `X` is the right dual of `X'`. -/
def doubleDualIso (X X' : C) [p : ExactPairing X X'] [q : ExactPairing X' X] :
    X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (exactPairingCongrLeft (rightDualIso (HasRightDual.exact (X := X)) p))
    HasRightDual.exact

/-- The isomorphism with the double dual carries the evaluation of the double dual to that of the
chosen left dual. -/
theorem doubleDualIso_evaluation (X X' : C) [p : ExactPairing X X'] [q : ExactPairing X' X] :
    (doubleDualIso X X').hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      X ◁ (rightDualIso (HasRightDual.exact (X := X)) p).hom ≫ ε_ X' X := by
  let r : ExactPairing (Xᘁ : C) X := exactPairingCongrLeft (rightDualIso HasRightDual.exact p)
  have := rightMate_comp_evaluation (V := (Xᘁ : C)) (V' := ((Xᘁ : C)ᘁ : C)) (U := (Xᘁ : C))
    (U' := X) (𝟙 (Xᘁ : C))
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this

/-- The loop at an endomorphism is the quantum trace of the endomorphism followed by the isomorphism
with the double dual. -/
theorem loopLeft_eq_quantumTraceB {X : C} (X' : C) [p : ExactPairing X X'] [q : ExactPairing X' X]
    (f : X ⟶ X) : loopLeft X' f = quantumTraceB (f ≫ (doubleDualIso X X').hom) := by
  have h : η_ X (Xᘁ : C) ≫ X ◁ (rightDualIso (HasRightDual.exact (X := X)) p).hom = η_ X X' := by
    have := coevaluation_comp_rightMate (V := X) (V' := X') (U := X) (U' := (Xᘁ : C)) (𝟙 X)
    rwa [id_whiskerRight, Category.comp_id] at this
  rw [loopLeft, quantumTraceB, comp_whiskerRight, Category.assoc, doubleDualIso_evaluation, ← h,
    Category.assoc, whisker_exchange_assoc]

/-- An isomorphism of an object with its double dual is determined by its evaluation. -/
private theorem doubleDual_ext {X : C} {a b : X ⟶ ((Xᘁ : C)ᘁ : C)}
    (h : a ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = b ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) :
    a = b := by
  have := congrArg (tensorRightHomEquiv X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙_ C)) h
  rwa [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation, cancel_mono] at this

variable [PivotalCategoryB C]

/-- For the duals of the pivotal structure the isomorphism of an object with its double dual is the
one of the pivotal structure. -/
theorem doubleDualIso_pivotalPairing (X : C) :
    letI := pivotalPairing X
    doubleDualIso X (Xᘁ : C) = PivotalCategoryB.pivotalIso X := by
  let _ := pivotalPairing X
  refine Iso.ext (doubleDual_ext ?_)
  rw [doubleDualIso_evaluation, rightDualIso_id, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  rfl

section Trace

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- **The loop for any chosen duals.** The scalar of the loop at an endomorphism `f` of `X`, for an
object `X'` that is a right and a left dual of `X`, is the trace of `f` followed by the automorphism
of `X` that compares the chosen duals with the pivotal structure. -/
theorem loopScalar_eq_sphericalTrace_comp {X : C} (X' : C) [ExactPairing X X'] [ExactPairing X' X]
    (f : X ⟶ X) : loopScalar k X' f = StateSum.sphericalTrace k X
      (f ≫ (doubleDualIso X X').hom ≫ (PivotalCategoryB.pivotalIso X).inv) := by
  refine Canon.endScalar_eq_iff.2 ?_
  rw [StateSum.sphericalTrace_smul_id, IsSpherical.leftTrace_eq_rightTrace,
    loopLeft_eq_quantumTraceB, PivotalCategoryB.rightTrace, quantumTraceB]
  simp

/-- **The loop and the trace.** In a spherical category the scalar of the loop at an endomorphism,
for the duals given by the pivotal structure, is the trace of the endomorphism. -/
theorem loopScalar_eq_sphericalTrace {X : C} (f : X ⟶ X) :
    letI := pivotalPairing X
    loopScalar k (Xᘁ : C) f = StateSum.sphericalTrace k X f := by
  let _ := pivotalPairing X
  rw [loopScalar_eq_sphericalTrace_comp, doubleDualIso_pivotalPairing, Iso.hom_inv_id,
    Category.comp_id]

/-- In a non-degenerate spherical category the loop for chosen duals is the trace, at every
endomorphism of the object, exactly when the chosen duals give the isomorphism of the pivotal
structure. -/
theorem forall_loopScalar_eq_iff (hC : IsNonDegenerate C) {X : C} (X' : C) [ExactPairing X X']
    [ExactPairing X' X] :
    (∀ f : X ⟶ X, loopScalar k X' f = StateSum.sphericalTrace k X f) ↔
      doubleDualIso X X' = PivotalCategoryB.pivotalIso X := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have h0 : (doubleDualIso X X').hom ≫ (PivotalCategoryB.pivotalIso X).inv - 𝟙 X = 0 := by
      refine (hC X X).2 _ fun f => ?_
      rw [← StateSum.sphericalTrace_smul_id (k := k), Preadditive.comp_sub, map_sub,
        ← loopScalar_eq_sphericalTrace_comp, h, Category.comp_id, sub_self, zero_smul]
    exact Iso.ext ((Iso.comp_inv_eq_id _).1 (sub_eq_zero.1 h0))
  · rw [loopScalar_eq_sphericalTrace_comp, h, Iso.hom_inv_id, Category.comp_id]

end Trace

end Published3.Links.TwoSidedLoop
