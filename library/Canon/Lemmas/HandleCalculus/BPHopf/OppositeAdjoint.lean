/-
The adjoint action through the inverse antipode.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Integrals

/-!
# The adjoint action through the inverse antipode

An element acts by multiplying on the left by the second factor of its coproduct and on the right
by the inverse antipode of the first, which passes under the object acted on.  This is an action;
precomposed with the antipode it multiplies by the antipode of the first factor on the left and by
the second factor on the right.

## Main definitions

* `HandleCalculus.Integrals.rightUnder`, `HandleCalculus.Integrals.adOp`: the actions.

## Main results

* `HandleCalculus.Integrals.mul_adOp`, `one_adOp`: the action laws.
* `HandleCalculus.Integrals.antipode_adOp`: the action precomposed with the antipode.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.Integrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] (I : Integrals X)

/-- An element passes under the object and multiplies by its inverse antipode from the right. -/
def rightUnder : X ⊗ X ⟶ X :=
  (β_ X X).inv ≫ X ◁ I.antiInv ≫ μ[X]

/-- The adjoint action through the inverse antipode. -/
def adOp : X ⊗ X ⟶ X :=
  Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ≫ I.rightUnder

/-- The inverse antipode fixes the unit. -/
@[reassoc (attr := simp)]
theorem one_antiInv : η[X] ≫ I.antiInv = η[X] :=
  (congrArg (· ≫ I.antiInv) (HopfObj.one_antipode X).symm).trans
    (by rw [Category.assoc, I.antipode_antiInv, Category.comp_id])

/-- The unit multiplies trivially from the right. -/
theorem one_rightUnder : η[X] ▷ X ≫ I.rightUnder = (λ_ X).hom := by
  rw [rightUnder, BraidedCategory.braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right,
    ← whiskerLeft_comp_assoc, one_antiInv, MonObj.mul_one]
  simp

/-- Multiplication from the right by a product is the iterated multiplication. -/
theorem mul_rightUnder :
    μ[X] ▷ X ≫ I.rightUnder = (α_ X X X).hom ≫ X ◁ I.rightUnder ≫ I.rightUnder := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ (β_ X (X ⊗ X)).inv ≫ X ◁ ((β_ X X).inv ≫ (I.antiInv ⊗ₘ I.antiInv) ≫ μ[X]) ≫
        μ[X] := by
        rw [rightUnder, BraidedCategory.braiding_inv_naturality_left_assoc,
          ← whiskerLeft_comp_assoc, I.mul_antiInv]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫
        (X ◁ I.antiInv) ▷ X ⊗≫ (X ⊗ X) ◁ I.antiInv ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [BraidedCategory.braiding_tensor_right_inv, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X ⊗≫
        X ◁ ((β_ X X).inv ≫ I.antiInv ▷ X) ⊗≫ ((X ⊗ X) ◁ I.antiInv ≫ μ[X] ▷ X) ⊗≫ μ[X] := by
        rw [m]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ ((β_ X X).inv ▷ X ≫ (X ⊗ X) ◁ I.antiInv) ⊗≫
        X ◁ (β_ X X).inv ⊗≫ μ[X] ▷ X ⊗≫ X ◁ I.antiInv ≫ μ[X] := by
        rw [whisker_exchange, ← BraidedCategory.braiding_inv_naturality_right]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).inv ⊗≫ X ◁ (X ◁ I.antiInv) ⊗≫
        ((β_ (X ⊗ X) X).inv ≫ μ[X] ▷ X) ≫ X ◁ I.antiInv ≫ μ[X] := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = _ := by
        rw [← BraidedCategory.braiding_inv_naturality_right, rightUnder]
        monoidal

/-- A product from the left and one from the right commute. -/
theorem mul_rightUnder_comm :
    X ◁ I.rightUnder ≫ μ[X] = (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
      X ◁ μ[X] ≫ I.rightUnder := by
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ X ⊗≫ (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫
        (μ[X] ▷ X ≫ X ◁ I.antiInv) ≫ μ[X] := by
        rw [rightUnder, BraidedCategory.braiding_inv_naturality_right_assoc,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X X).hom ≫ (β_ X X).inv) ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫
        X ◁ X ◁ I.antiInv ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, MonObj.mul_assoc, rightUnder]
        monoidal

/-- The unit acts trivially. -/
theorem one_adOp : η[X] ▷ X ≫ I.adOp = (λ_ X).hom := by
  rw [adOp, ← comp_whiskerRight_assoc, Bimon.one_comul]
  calc _ = 𝟙 _ ⊗≫ (η[X] ▷ (𝟙_ C ⊗ X) ≫ X ◁ (η[X] ▷ X ≫ μ[X])) ≫ I.rightUnder := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ η[X] ▷ X ≫ I.rightUnder := by
        rw [MonObj.one_mul]
        monoidal
    _ = _ := by
        rw [one_rightUnder]
        monoidal

/-- A product acts by the iterated action. -/
theorem mul_adOp : μ[X] ▷ X ≫ I.adOp = (α_ X X X).hom ≫ X ◁ I.adOp ≫ I.adOp := by
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((μ[X] ▷ ((X ⊗ X) ⊗ X)) ≫ X ◁ (μ[X] ▷ X ≫ μ[X])) ≫ I.rightUnder := by
        rw [adOp, ← comp_whiskerRight_assoc, BimonObj.mul_comul]
        simp only [tensorμ, tensorHom_def μ[X] μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ▷ X ⊗≫ X ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        (X ⊗ X) ◁ (X ◁ μ[X] ≫ μ[X]) ⊗≫ (μ[X] ▷ X ≫ I.rightUnder) := by
        rw [← whisker_exchange, MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ▷ X ⊗≫
        X ◁ (((β_ X X).hom ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ μ[X]) ⊗≫ X ◁ μ[X] ≫ I.rightUnder) ≫
          I.rightUnder := by
        rw [mul_rightUnder]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ▷ X ⊗≫ X ◁ (X ◁ (X ◁ μ[X])) ⊗≫
        X ◁ ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ≫ I.rightUnder) ≫
          I.rightUnder := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (Δ[X] ▷ X ⊗≫ X ◁ μ[X]) ⊗≫
        X ◁ (X ◁ I.rightUnder ≫ μ[X]) ≫ I.rightUnder := by
        rw [← mul_rightUnder_comm, tensorHom_def Δ[X] Δ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ I.adOp) ⊗≫ X ◁ μ[X] ≫ I.rightUnder := by
        simp only [adOp]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [adOp]
        monoidal

/-- The action precomposed with the antipode. -/
theorem antipode_adOp :
    𝒮[X] ▷ X ≫ I.adOp = Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫ ((𝒮[X] ▷ X ≫ μ[X]) ▷ X ≫ μ[X]) := by
  calc _ = Δ[X] ▷ X ⊗≫ ((β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ▷ X ⊗≫
        (β_ X X).inv ▷ X ⊗≫ X ◁ (β_ X X).inv ⊗≫ μ[X] ▷ X ≫ X ◁ I.antiInv ≫ μ[X] := by
        rw [adOp, ← comp_whiskerRight_assoc, HopfObj.antipode_comul, rightUnder,
          BraidedCategory.braiding_inv_naturality_right_assoc,
          BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = Δ[X] ▷ X ⊗≫ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ ((β_ X X).hom ≫ (β_ X X).inv)) ▷ X ⊗≫
        X ◁ (β_ X X).inv ⊗≫ (μ[X] ▷ X ≫ X ◁ I.antiInv) ≫ μ[X] := by
        rw [← BraidedCategory.braiding_naturality]
        monoidal
    _ = Δ[X] ▷ X ⊗≫ 𝒮[X] ▷ (X ⊗ X) ⊗≫ X ◁ ((𝒮[X] ▷ X) ≫ (β_ X X).inv) ⊗≫
        X ◁ X ◁ I.antiInv ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← whisker_exchange, Iso.hom_inv_id, Category.comp_id, tensorHom_def]
        monoidal
    _ = Δ[X] ▷ X ⊗≫ 𝒮[X] ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ⊗≫
        X ◁ X ◁ (𝒮[X] ≫ I.antiInv) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality_left]
        monoidal
    _ = Δ[X] ▷ X ⊗≫ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).inv) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [I.antipode_antiInv]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

end HandleCalculus.Integrals
