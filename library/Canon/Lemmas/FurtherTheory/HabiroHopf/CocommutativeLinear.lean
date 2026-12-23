/-
Linearity for a braided cocommutative adjoint action.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Linear

/-!
# Linearity for a braided cocommutative adjoint action

If the adjoint action of a Hopf algebra is braided cocommutative, the crossing of the algebra with
any module is linear, and with it the coproduct.  So a pair made from a linear ribbon morphism is
invariant.

## Main results

* `StatementNotions.braiding_linear`: the crossing with a module.
* `StatementNotions.comul_linear`: the coproduct.
* `StatementNotions.pair_linear_of_ribbon`: the pair of a ribbon morphism.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra HandleCalculus.FreeBP
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Z : C}

/-- The adjoint action as a convolution of the product with the antipode. -/
theorem adjointAct_eq_convRight : adjointAct X = convRight μ[X] 𝒮[X] := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ X ◁ (X ◁ 𝒮[X]) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [adjointAct, compAct, rightAct]
        monoidal
    _ = _ := by
        rw [m, convRight, tensorHom_def']
        monoidal

/-- A map linear for multiplication from both sides is linear for the adjoint action. -/
theorem isLinear_of_mul {f : X ⟶ X} (hl : X ◁ f ≫ μ[X] = μ[X] ≫ f)
    (hr : f ▷ X ≫ μ[X] = μ[X] ≫ f) : IsLinear (adjointAct X) (adjointAct X) f := by
  have hr' : IsLinear (rightAct X) (rightAct X) f := by
    simp only [IsLinear, rightAct, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, hr]
  exact hr'.compose hl

section Cocommutative

variable (h : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X =
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv)
include h

/-- The inverse crossing of a free factor and the adjoint one is linear. -/
theorem braidingInv_linear_mul :
    IsLinear (tensorAct μ[X] (adjointAct X)) (tensorAct (adjointAct X) μ[X]) (β_ X X).inv := by
  refine IsLinear.of_generate_left IsModule.adjoint (IsModule.adjoint.tensor IsModule.mul) ?_
  have e : unitNext X X ≫ (β_ X X).inv = nextUnit X X := by
    simp only [unitNext, nextUnit, Category.assoc]
    rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    simp
  rw [e, nextUnit, tensorAct_insert_right, reassoc_of% (tensorAct_unitNext (adjointAct X)),
    MonObj.mul_one, Iso.inv_hom_id, tensorHom_id]
  exact h

/-- The crossing of the adjoint factor with any module is linear. -/
theorem braiding_linear {b : X ⊗ Z ⟶ Z} (hb : IsModule b) :
    IsLinear (tensorAct (adjointAct X) b) (tensorAct b (adjointAct X))
      (β_ X Z).hom := by
  set a := adjointAct X
  have hβ := (braidingInv_linear_mul h).inverse (Iso.inv_hom_id _) (Iso.hom_inv_id _)
  have hq : IsLinear (tensorAct μ[X] (trivialAct X Z)) b b := by
    simp only [IsLinear, tensorAct_trivial_right, actLeft, Category.assoc, hb.mul_act,
      Iso.inv_hom_id_assoc]
  have hz : IsLinear (tensorAct a (trivialAct X Z)) (tensorAct (trivialAct X Z) a)
      (β_ X Z).hom := by
    simp only [IsLinear, tensorAct_trivial_left, tensorAct_trivial_right, actLeft, actRight,
      Category.assoc]
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    simp
  have s : ((ρ_ X).inv ≫ X ◁ η[X]) ▷ Z ≫ (α_ X X Z).hom ≫ X ◁ b = 𝟙 (X ⊗ Z) := by
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hb.one_act]
    monoidal
  refine IsLinear.of_epi ((IsLinear.id a).tensor hq)
    (((ρ_ X).inv ≫ X ◁ η[X]) ▷ Z ≫ (α_ X X Z).hom) (by simpa [id_tensorHom] using s) ?_
  rw [id_tensorHom, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom, ← tensorHom_id, ← id_tensorHom, ← tensorHom_id]
  simp only [Category.assoc]
  exact (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
    ((hβ.tensor (IsLinear.id _)).comp (associator_linear.comp
      (((IsLinear.id _).tensor hz).comp
        ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
          (hq.tensor (IsLinear.id a))))))

/-- The coproduct is linear for the adjoint action. -/
theorem comul_linear :
    IsLinear (adjointAct X) (tensorAct (adjointAct X) (adjointAct X)) Δ[X] := by
  set a := adjointAct X
  have hμ : IsLinear (tensorAct a μ[X]) μ[X] μ[X] := IsModule.mul.act_linear
  have hm : IsLinear (tensorAct (tensorAct a a) (tensorAct μ[X] μ[X]))
      (tensorAct μ[X] μ[X]) μ[X ⊗ X] := by
    rw [MonObj.tensorObj.mul_def, tensorμ]
    simp only [← tensorHom_id, ← id_tensorHom, Category.assoc]
    exact associator_linear.comp
      (((IsLinear.id a).tensor
          (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _))).comp
        (((IsLinear.id a).tensor ((braiding_linear h IsModule.mul).tensor
          (IsLinear.id _))).comp
          (((IsLinear.id a).tensor associator_linear).comp
            ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
              (hμ.tensor hμ)))))
  have hΔ : X ◁ Δ[X] ≫ tensorAct μ[X] μ[X] = μ[X] ≫ Δ[X] := by
    simp only [tensorAct_eq, BimonObj.mul_comul, pairAct, tensorHom_def', Category.assoc]
  have hg : Δ[X] ≫ (Δ[X] ⊗ₘ (𝒮[X] ≫ Δ[X])) ≫ μ[X ⊗ X] = ε[X] ≫ η[X ⊗ X] := by
    rw [← Category.id_comp (Δ[X]), ← tensorHom_comp_tensorHom, MonObj.tensorObj.mul_def]
    simp only [Category.id_comp, Category.assoc, ← BimonObj.mul_comul, id_tensorHom]
    rw [reassoc_of% (HopfObj.antipode_right X), BimonObj.one_comul]
  have hu : (ρ_ X).inv ≫ X ◁ η[X ⊗ X] ≫ tensorAct μ[X] μ[X] = Δ[X] := by
    rw [← BimonObj.one_comul, MonoidalCategory.whiskerLeft_comp, Category.assoc, hΔ,
      MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have h₁ : convRight (a ≫ Δ[X]) Δ[X] = μ[X] ≫ Δ[X] := by
    rw [← Category.id_comp Δ[X], convRight, ← tensorHom_comp_tensorHom,
      MonObj.tensorObj.mul_def]
    simp only [Category.id_comp, Category.assoc, ← BimonObj.mul_comul]
    have := congrArg (X ◁ ((ρ_ X).inv ≫ X ◁ η[X]) ≫ ·) hμ
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, MonObj.mul_one,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
    rw [← Category.assoc (X ◁ _), tensorAct_insert_right, MonObj.mul_one, Iso.inv_hom_id] at this
    simpa using (congrArg (· ≫ Δ[X]) this).symm
  have h₂ : convRight (X ◁ Δ[X] ≫ tensorAct a a) Δ[X] = μ[X] ≫ Δ[X] := by
    have e : Δ[X] ≫ (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ η[X ⊗ X] ≫ μ[X ⊗ X] = Δ[X] := by
      rw [MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
    conv_rhs => rw [← hΔ, ← e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hm, ← MonoidalCategory.whiskerLeft_comp_assoc (f := (ρ_ (X ⊗ X)).inv),
      reassoc_of% (tensorAct_insert_right (tensorAct a a) (tensorAct μ[X] μ[X]) η[X ⊗ X]), hu,
      convRight, ← Category.id_comp Δ[X], ← tensorHom_comp_tensorHom]
    calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (X ◁ Δ[X]) ▷ X ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
          simp only [Category.id_comp, tensorHom_id]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ Δ[X] ▷ X) ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ▷ X ≫ (X ⊗ X) ◁ Δ[X]) ⊗≫ X ◁ (β_ X (X ⊗ X)).hom ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
          rw [← BraidedCategory.braiding_naturality_right]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have := congrArg (convRight · (𝒮[X] ≫ Δ[X])) (h₁.trans h₂.symm)
  simp only [convRight_cancel _ hg] at this
  exact this.symm

/-- A pair made from a linear ribbon morphism is invariant under the adjoint action. -/
theorem pair_linear_of_ribbon {r : X ≅ X} {w : 𝟙_ C ⟶ X ⊗ X}
    (hw : w = η[X] ≫ r.inv ≫ Δ[X] ≫ (r.hom ⊗ₘ r.hom))
    (hr : IsLinear (adjointAct X) (adjointAct X) r.hom) :
    IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) w := by
  rw [hw]
  exact one_linear.comp ((hr.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
    ((comul_linear h).comp (hr.tensor hr)))

end Cocommutative

end StatementNotions
