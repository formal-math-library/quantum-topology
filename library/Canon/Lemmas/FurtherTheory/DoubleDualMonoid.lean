/-
The double right dual of a monoid object, through mates.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.TensorCat.DoubleDualUnit
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The multiplication and the unit of the double dual of a monoid object

In a right rigid monoidal category the multiplication `μ` of a monoid object `A` has the mate
`Δ : Aᘁ ⟶ Aᘁ ⊗ Aᘁ`, and the mate of `Δ` is `μᘁᘁ` after the comparison
`Aᘁᘁ ⊗ Aᘁᘁ ⟶ (A ⊗ A)ᘁᘁ`; likewise for the unit.

* `FurtherTheory.exists_mul_mates`, `FurtherTheory.exists_one_mates`.
-/

universe v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory ExactPairing TensorCat

open scoped MonObj

noncomputable section

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : Mon C)

/-- The double dual of the multiplication is the mate of its mate. -/
theorem exists_mul_mates :
    ∃ Δ : (A.Xᘁ : C) ⟶ (A.Xᘁ : C) ⊗ (A.Xᘁ : C),
      AreMates μ[A.X] Δ ∧
        AreMates Δ (inv (doubleDualTensorHom A.X A.X) ≫ (μ[A.X]ᘁ)ᘁ) := by
  have hT : AreMates (X₁ := A.X ⊗ A.X) (X₂ := A.X ⊗ A.X) (𝟙 (A.X ⊗ A.X))
      (rightDualTensorIso A.X A.X).hom :=
    areMates_rightDualIso_hom _ _
  refine ⟨(μ[A.X])ᘁ ≫ (rightDualTensorIso A.X A.X).hom, ?_, ?_⟩
  · simpa using hT.comp (areMates_rightAdjointMate μ[A.X])
  · have hd : AreMates (rightDualTensorIso A.X A.X).inv (doubleDualTensorHom A.X A.X) := by
      have h := (areMates_rightDualIso_hom
        (HasRightDual.exact (X := (A.Xᘁ : C) ⊗ (A.Xᘁ : C)))
        (ExactPairing.tensor (X₁ := (A.Xᘁ : C)) (X₂ := (A.Xᘁ : C))
          (Y₁ := ((A.Xᘁ : C)ᘁ : C)) (Y₂ := ((A.Xᘁ : C)ᘁ : C)))).comp
        (areMates_rightAdjointMate (rightDualTensorIso A.X A.X).inv)
      rwa [Category.id_comp] at h
    have hd' : AreMates (rightDualTensorIso A.X A.X).hom (inv (doubleDualTensorHom A.X A.X)) :=
      AreMates.inv (f := (rightDualTensorIso A.X A.X).symm)
        (g := asIso (doubleDualTensorHom A.X A.X)) hd
    exact (areMates_rightAdjointMate (rightAdjointMate μ[A.X])).comp hd'

/-- The double dual of the unit is the mate of its mate. -/
theorem exists_one_mates :
    ∃ e : (A.Xᘁ : C) ⟶ 𝟙_ C,
      @AreMates C _ _ (𝟙_ C) (𝟙_ C) A.X (A.Xᘁ : C) exactPairingUnit _ η[A.X] e ∧
        @AreMates C _ _ (A.Xᘁ : C) ((A.Xᘁ : C)ᘁ : C) (𝟙_ C) (𝟙_ C) _ exactPairingUnit e
          ((doubleDualUnitIso C).inv ≫ (η[A.X]ᘁ)ᘁ) := by
  have hu : @AreMates C _ _ _ _ _ _
      (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) exactPairingUnit
      (𝟙 (𝟙_ C)) (unitIsoRightDual (C := C)).hom :=
    areMates_rightDualIso_hom _ _
  have hu' : @AreMates C _ _ _ _ _ _ exactPairingUnit
      (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))
      (𝟙 (𝟙_ C)) (unitIsoRightDual (C := C)).inv :=
    AreMates.inv (f := Iso.refl _) hu
  refine ⟨(η[A.X])ᘁ ≫ (unitIsoRightDual (C := C)).inv, ?_, ?_⟩
  · simpa using hu'.comp (areMates_rightAdjointMate η[A.X])
  · have hi : @AreMates C _ _ _ _ _ _ _ exactPairingUnit
        (unitIsoRightDual (C := C)).inv (doubleDualUnitIso C).inv := by
      simpa [doubleDualUnitIso] using
        (areMates_rightAdjointMate (unitIsoRightDual (C := C)).inv).comp hu
    exact (areMates_rightAdjointMate (rightAdjointMate η[A.X])).comp hi

end

end FurtherTheory
