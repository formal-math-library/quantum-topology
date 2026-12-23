import Canon.Lemmas.AGS.CharacterLoop
import Canon.Lemmas.AGS.FamilyLift

/-!
# Actions of a braided tensor product

An algebra `A` that acts on `W` and an algebra `B` that acts on `Y` give an action of the braided
tensor product `A ⊗ B` on `W ⊗ Y`, in which `B` is carried past `W`.

## Main results

* `FurtherTheory.AGS.productAction`: the action.
* `FurtherTheory.AGS.mul_comp_productAction`, `FurtherTheory.AGS.one_comp_productAction`: its laws.
* `FurtherTheory.AGS.inl_comp_productAction`, `FurtherTheory.AGS.inr_comp_productAction`: the
  actions of the two factors.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {A B W Y : C}

/-- The action of `A ⊗ B` on `W ⊗ Y` by actions of `A` on `W` and of `B` on `Y`: the factor `B`
crosses `W` by the braiding. -/
def productAction (act : A ⊗ W ⟶ W) (act' : B ⊗ Y ⟶ Y) : (A ⊗ B) ⊗ (W ⊗ Y) ⟶ W ⊗ Y :=
  tensorμ A B W Y ≫ (act ⊗ₘ act')

/-- The product of two actions, one after the other. -/
theorem productAction_eq (act : A ⊗ W ⟶ W) (act' : B ⊗ Y ⟶ Y) :
    productAction act act' = (α_ A B (W ⊗ Y)).hom ≫ A ◁ ((α_ B W Y).inv ≫ (β_ B W).hom ▷ Y ≫
      (α_ W B Y).hom ≫ W ◁ act') ≫ (α_ A W Y).inv ≫ act ▷ Y := by
  rw [productAction, tensorμ, MonoidalCategory.tensorHom_def']
  monoidal

variable {act : A ⊗ W ⟶ W} {act' : B ⊗ Y ⟶ Y}

/-- Maps into the two factors act by the product of their actions. -/
theorem tensorHom_comp_productAction {P Q : C} (x : P ⟶ A) (y : Q ⟶ B) :
    (x ⊗ₘ y) ▷ (W ⊗ Y) ≫ productAction act act' = productAction (x ▷ W ≫ act) (y ▷ Y ≫ act') := by
  rw [productAction, productAction, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]

/-- The product of two actions respects the product of the braided tensor product. -/
theorem mul_comp_productAction [MonObj A] [MonObj B]
    (h : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (h' : μ[B] ▷ Y ≫ act' = (α_ B B Y).hom ≫ B ◁ act' ≫ act') :
    μ[A ⊗ B] ▷ (W ⊗ Y) ≫ productAction act act' =
      (α_ (A ⊗ B) (A ⊗ B) (W ⊗ Y)).hom ≫ (A ⊗ B) ◁ productAction act act' ≫
        productAction act act' := by
  have e : μ[A ⊗ B] = tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) := rfl
  have ha := tensor_associativity A B A B W Y
  rw [e, productAction, comp_whiskerRight_assoc, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, h, h', ← tensorHom_comp_tensorHom, reassoc_of% ha,
    ← tensorHom_comp_tensorHom, ← tensorμ_natural_right_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The product of two actions respects the unit of the braided tensor product. -/
theorem one_comp_productAction [MonObj A] [MonObj B] (h : η[A] ▷ W ≫ act = (λ_ W).hom)
    (h' : η[B] ▷ Y ≫ act' = (λ_ Y).hom) :
    η[A ⊗ B] ▷ (W ⊗ Y) ≫ productAction act act' = (λ_ (W ⊗ Y)).hom := by
  have e : η[A ⊗ B] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := rfl
  rw [e, productAction, comp_whiskerRight_assoc, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, h, h', tensor_left_unitality]

/-- The first factor acts on the first object. -/
theorem inl_comp_productAction {e : 𝟙_ C ⟶ B} (h : e ▷ Y ≫ act' = (λ_ Y).hom) :
    ((ρ_ A).inv ≫ A ◁ e) ▷ (W ⊗ Y) ≫ productAction act act' = (α_ A W Y).inv ≫ act ▷ Y := by
  rw [productAction, comp_whiskerRight_assoc, ← id_tensorHom, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, h, tensorμ, braiding_tensorUnit_left, MonoidalCategory.tensorHom_def]
  monoidal

/-- The second factor acts on the second object, carried past the first. -/
theorem inr_comp_productAction {e : 𝟙_ C ⟶ A} (h : e ▷ W ≫ act = (λ_ W).hom) :
    ((λ_ B).inv ≫ e ▷ B) ▷ (W ⊗ Y) ≫ productAction act act' =
      (α_ B W Y).inv ≫ (β_ B W).hom ▷ Y ≫ (α_ W B Y).hom ≫ W ◁ act' := by
  rw [productAction, comp_whiskerRight_assoc, ← tensorHom_id e B, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, h, id_whiskerRight, Category.id_comp, tensorμ,
    MonoidalCategory.tensorHom_def]
  monoidal

/-- The operator of a matrix with entries in the first factor. -/
theorem matrixOperator_inl {e : 𝟙_ C ⟶ B} (h : e ▷ Y ≫ act' = (λ_ Y).hom) {V : C}
    [HasRightDual V] (x : (Vᘁ : C) ⊗ V ⟶ A) :
    matrixOperator (productAction act act') (x ≫ (ρ_ A).inv ≫ A ◁ e) =
      extendRight Y (matrixOperator act x) := by
  refine matrixOperator_eq _ _ ?_
  rw [comp_whiskerRight_assoc, inl_comp_productAction h, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, whiskerRight_comp_eq act x, dualEval_eq, dualEval_eq]
  simp only [extendRight]
  monoidal

/-- The operator of a matrix with entries in the second factor. -/
theorem matrixOperator_inr {e : 𝟙_ C ⟶ A} (h : e ▷ W ≫ act = (λ_ W).hom) {V : C}
    [HasRightDual V] (y : (Vᘁ : C) ⊗ V ⟶ B) :
    matrixOperator (productAction act act') (y ≫ (λ_ B).inv ≫ e ▷ B) =
      conjLeft W (matrixOperator act' y) := by
  refine matrixOperator_eq _ _ ?_
  rw [comp_whiskerRight_assoc, inr_comp_productAction h, dualEval_conjLeft,
    ← whiskerRight_comp_eq, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- The operator of the product of a matrix with entries in the first factor and one with entries
in the second. -/
theorem matrixOperator_comul {V : C} [HasRightDual V] (x : (Vᘁ : C) ⊗ V ⟶ A)
    (y : (Vᘁ : C) ⊗ V ⟶ B) :
    matrixOperator (productAction act act') ((matrixComonoid V).comul ≫ (x ⊗ₘ y)) =
      conjLeft W (matrixOperator act' y) ≫ extendRight Y (matrixOperator act x) := by
  refine matrixOperator_eq _ _ ?_
  rw [comp_whiskerRight_assoc, tensorHom_comp_productAction, productAction_eq,
    whiskerRight_comp_eq act', ← dualEval_conjLeft, whiskerRight_comp_eq act]
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ▷ (W ⊗ Y) ≫ _ = _
  generalize conjLeft W (matrixOperator act' y) = g
  generalize matrixOperator act x = h
  calc
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((λ_ (V ⊗ W ⊗ Y)).inv ≫ η_ V (Vᘁ : C) ▷ (V ⊗ W ⊗ Y) ≫
        (α_ _ _ _).hom ≫ V ◁ dualEval V g) ⊗≫ dualEval V h ▷ Y := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ g ⊗≫ dualEval V h ▷ Y := by
      rw [show (λ_ (V ⊗ W ⊗ Y)).inv ≫ η_ V (Vᘁ : C) ▷ (V ⊗ W ⊗ Y) ≫ (α_ _ _ _).hom ≫
        V ◁ dualEval V g = g from (tensorLeftHomEquiv _ V (Vᘁ : C) _).apply_symm_apply g]
    _ = _ := by
      rw [← whiskerLeft_dualEval, dualEval_eq, dualEval_eq, extendRight]
      monoidal

/-- The operator of an invariant element of the first factor. -/
theorem invariantOperator_inl {e : 𝟙_ C ⟶ B} (h : e ▷ Y ≫ act' = (λ_ Y).hom) (x : 𝟙_ C ⟶ A) :
    invariantOperator (productAction act act') (x ≫ (ρ_ A).inv ≫ A ◁ e) =
      invariantOperator act x ▷ Y := by
  rw [invariantOperator, comp_whiskerRight_assoc, inl_comp_productAction h]
  monoidal

/-- The operator of an invariant element of the second factor. -/
theorem invariantOperator_inr {e : 𝟙_ C ⟶ A} (h : e ▷ W ≫ act = (λ_ W).hom) (y : 𝟙_ C ⟶ B) :
    invariantOperator (productAction act act') (y ≫ (λ_ B).inv ≫ e ▷ B) =
      W ◁ invariantOperator act' y := by
  rw [invariantOperator, comp_whiskerRight_assoc, inr_comp_productAction h,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    braiding_tensorUnit_left]
  monoidal

end FurtherTheory.AGS
