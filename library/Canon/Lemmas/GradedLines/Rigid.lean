import Canon.Lemmas.GradedLines.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of graded lines

When the degrees form a group, the category of graded lines `GradedLines.Lines χ` is left rigid:
the left dual of the line of degree `a` is the line of degree `-a`, with unit and counit the
scalar `1`. The mates of morphisms and the comparison of the dual of a tensor product with the
tensor product of the duals are computed as scalars.
-/

namespace GradedLines

open CategoryTheory MonoidalCategory

universe u w

variable {A : Type u} [AddCommGroup A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- The line of degree `-a` is a left dual of the line of degree `a`, with unit and counit the
scalar `1`. -/
instance Lines.hasLeftDual (X : Lines χ) : HasLeftDual X where
  leftDual := ⟨-X.deg⟩
  exact :=
    { coevaluation' := Lines.ofScalar (neg_add_cancel X.deg).symm 1
      evaluation' := Lines.ofScalar (add_neg_cancel X.deg) 1
      coevaluation_evaluation' := Lines.hom_ext (by simp)
      evaluation_coevaluation' := Lines.hom_ext (by simp) }

/-- The category of graded lines is left rigid when the degrees form a group: every line has a left
dual. -/
instance : LeftRigidCategory (Lines χ) where

/-- The left dual of a line has the opposite degree. -/
@[simp]
theorem Lines.deg_leftDual (X : Lines χ) : (ᘁX : Lines χ).deg = -X.deg := rfl

/-- The unit of the duality has the scalar `1`. -/
@[simp]
theorem Lines.scalar_coevaluation (X : Lines χ) : Lines.scalar (η_ (ᘁX) X) = 1 := rfl

/-- The counit of the duality has the scalar `1`. -/
@[simp]
theorem Lines.scalar_evaluation (X : Lines χ) : Lines.scalar (ε_ (ᘁX) X) = 1 := rfl

/-- The mate of a morphism has the same scalar. -/
@[simp]
theorem Lines.scalar_leftAdjointMate {X Y : Lines χ} (f : X ⟶ Y) :
    Lines.scalar (ᘁf) = Lines.scalar f := by
  simp [leftAdjointMate]

/-- The unit of the tensor product of two dual pairs has the scalar `1`. -/
theorem Lines.scalar_tensor_coevaluation (X Y : Lines χ) :
    Lines.scalar (@ExactPairing.coevaluation _ _ _ ((ᘁY : Lines χ) ⊗ (ᘁX : Lines χ)) (X ⊗ Y)
      ExactPairing.tensor) = 1 := by
  rw [ExactPairing.tensor_coevaluation]
  simp [monoidalComp]

/-- The counit of the tensor product of two dual pairs has the scalar `1`. -/
theorem Lines.scalar_tensor_evaluation (X Y : Lines χ) :
    Lines.scalar (@ExactPairing.evaluation _ _ _ ((ᘁY : Lines χ) ⊗ (ᘁX : Lines χ)) (X ⊗ Y)
      ExactPairing.tensor) = 1 := by
  rw [ExactPairing.tensor_evaluation]
  simp [monoidalComp]

/-- The comparison of the dual of a tensor product with the tensor product of the duals has the
scalar `1`. -/
@[simp]
theorem Lines.scalar_leftDualTensorIso_hom (X Y : Lines χ) :
    Lines.scalar (leftDualTensorIso X Y).hom = 1 := by
  have h := Lines.scalar_tensor_coevaluation X Y
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate]
  simp only [Lines.scalar_comp, Lines.scalar_whiskerRight, Lines.scalar_whiskerLeft,
    Lines.scalar_id, Lines.scalar_leftUnitor_inv, Lines.scalar_associator_hom,
    Lines.scalar_rightUnitor_hom, one_mul, mul_one]
  rw [h]
  exact one_mul _

/-- The inverse of the comparison of the dual of a tensor product with the tensor product of the
duals has the scalar `1`. -/
@[simp]
theorem Lines.scalar_leftDualTensorIso_inv (X Y : Lines χ) :
    Lines.scalar (leftDualTensorIso X Y).inv = 1 := by
  have h := Lines.scalar_tensor_evaluation X Y
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate]
  simp only [Lines.scalar_comp, Lines.scalar_whiskerRight, Lines.scalar_whiskerLeft,
    Lines.scalar_id, Lines.scalar_leftUnitor_inv, Lines.scalar_associator_hom,
    Lines.scalar_rightUnitor_hom, one_mul, mul_one]
  rw [h]
  exact mul_one _

end GradedLines
