import Canon.Lemmas.AGS.MatrixAction

/-!
# The exchange of two matrices from that of their operators

In a braided category a map `Vᘁ ⊗ V ⟶ A` into an object that acts is a matrix, and has an operator
on `V ⊗ W`.  If the operators of two matrices commute, one of them carried past the object of the
other, then the matrices act one after the other in the two orders up to the braiding.

## Main results

* `FurtherNotions.ModuliAlgebra.braiding_exchange_of_commute`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- Two matrices in succession, by their operators. -/
theorem leg_comp_leg {A B W W₁ W₂ : C} {a : A ⊗ W ⟶ W₁} {b : B ⊗ W₁ ⟶ W₂} {U V : C}
    [HasRightDual U] [HasRightDual V] (x : (Uᘁ : C) ⊗ U ⟶ B) (y : (Vᘁ : C) ⊗ V ⟶ A) :
    (x ⊗ₘ y) ▷ W ≫ (α_ B A W).hom ≫ B ◁ a ≫ b =
      AGS.legBracket U V W ≫ (legShuffle U V (V ⊗ W)).hom ≫
        dualEval V (dualEval U (U ◁ AGS.matrixOperator a y ≫
          conjLeft V (AGS.matrixOperator b x))) := by
  rw [← whiskerLeft_dualEval_comp_dualEval, AGS.tensorHom_whiskerRight_comp,
    AGS.whiskerRight_comp_eq a, AGS.whiskerRight_comp_eq b]
  simp only [AGS.legBracket, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The exchange of two matrices** whose operators commute, one of them carried past the object
of the other. -/
theorem braiding_exchange_of_commute {A B W : C} {a : A ⊗ W ⟶ W} {b : B ⊗ W ⟶ W} {U V : C}
    [HasRightDual U] [HasRightDual V] {x : (Uᘁ : C) ⊗ U ⟶ B} {y : (Vᘁ : C) ⊗ V ⟶ A}
    (h : U ◁ AGS.matrixOperator a y ≫ conjLeft V (AGS.matrixOperator b x) =
      conjLeft V (AGS.matrixOperator b x) ≫ U ◁ AGS.matrixOperator a y) :
    (x ⊗ₘ y) ▷ W ≫ (α_ B A W).hom ≫ B ◁ a ≫ b =
      (β_ ((Uᘁ : C) ⊗ U) ((Vᘁ : C) ⊗ V)).hom ▷ W ≫ (y ⊗ₘ x) ▷ W ≫ (α_ A B W).hom ≫
        A ◁ b ≫ a := by
  rw [leg_comp_leg, h, AGS.tensorHom_whiskerRight_comp, AGS.whiskerRight_comp_eq b,
    AGS.whiskerRight_comp_eq a]
  generalize AGS.matrixOperator a y = g
  generalize AGS.matrixOperator b x = k
  have hU : dualEval U (conjLeft V k ≫ U ◁ g) =
      𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) V).hom ▷ W ⊗≫ V ◁ dualEval U k ⊗≫ g := by
    rw [← dualEval_comp]
    simp only [dualEval_eq, conjLeft]
    calc _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (β_ U V).hom ▷ W ⊗≫ (Uᘁ : C) ◁ V ◁ k ⊗≫
          ((Uᘁ : C) ◁ (β_ U V).inv ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V) ▷ W ⊗≫ g := by monoidal
      _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (β_ U V).hom ▷ W ⊗≫ (((Uᘁ : C) ⊗ V) ◁ k ≫
          (β_ (Uᘁ : C) V).hom ▷ (U ⊗ W)) ⊗≫ V ◁ ε_ U (Uᘁ : C) ▷ W ⊗≫ g := by
        rw [braiding_inv_comp_evaluation V U]; monoidal
      _ = _ := by
        rw [whisker_exchange, braiding_tensor_left_hom]; monoidal
  rw [hU]
  simp only [AGS.legBracket, legShuffle, dualEval_eq, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, braiding_tensor_right_hom]
  monoidal

end FurtherNotions.ModuliAlgebra
