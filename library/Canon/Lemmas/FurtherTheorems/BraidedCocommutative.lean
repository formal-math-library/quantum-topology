import Canon.StatementNotions.HabiroHopf
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Braided cocommutative adjoint actions in symmetric categories

In a symmetric monoidal category the adjoint action of a Hopf algebra is braided cocommutative if
the Hopf algebra is cocommutative.  The converse fails: it is so for every commutative Hopf algebra
as well.

## Main results

* `StatementNotions.isBraidedCocommutative_of_isCommComonObj`
* `StatementNotions.isBraidedCocommutative_of_isCommMonObj`
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (X : C)
  [HopfObj X]

/-- **The adjoint action of a cocommutative Hopf algebra** is braided cocommutative in a symmetric
category. -/
theorem isBraidedCocommutative_of_isCommComonObj [IsCommComonObj X] :
    IsBraidedCocommutative X := by
  rw [IsBraidedCocommutative, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, IsCommComonObj.comul_comm]

/-- The adjoint action of a commutative Hopf algebra is trivial in a symmetric category. -/
theorem adjointAction_of_isCommMonObj [IsCommMonObj X] :
    adjointAction X = ε[X] ▷ X ≫ (λ_ X).hom := by
  have h : X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X] =
      (α_ X X X).inv ≫ (X ◁ 𝒮[X] ≫ μ[X]) ▷ X ≫ μ[X] := by
    rw [tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc, MonObj.mul_assoc,
      ← associator_inv_naturality_right_assoc, ← associator_inv_naturality_middle_assoc,
      Iso.inv_hom_id_assoc]
    simp only [← whiskerLeft_comp_assoc]
    rw [← BraidedCategory.braiding_naturality_left_assoc, IsCommMonObj.mul_comm]
  change Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫
    μ[X] = _
  rw [h, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, HopfObj.antipode_right,
    comp_whiskerRight_assoc, MonObj.one_mul]

/-- **The adjoint action of a commutative Hopf algebra** is braided cocommutative in a symmetric
category. -/
theorem isBraidedCocommutative_of_isCommMonObj [IsCommMonObj X] : IsBraidedCocommutative X := by
  rw [IsBraidedCocommutative, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    adjointAction_of_isCommMonObj]
  have h : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (ε[X] ▷ X ≫ (λ_ X).hom) = 𝟙 _ := by
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ComonObj.comul_counit]
    simp
  have h' : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      (ε[X] ▷ X ≫ (λ_ X).hom) ▷ X = (β_ X X).hom := by
    rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ComonObj.counit_comul]
    simp
  rw [h', reassoc_of% h]

end StatementNotions
