import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.PatternMap

/-!
# Matrices that commute with an algebra through the field goal

Let `M` be an algebra in a braided category.  It acts on `V ⊗ M` by the product past `V`, where the
strand of `M` crosses `V` by the braiding or by its inverse.  A quantum moment map is a map whose
matrices, as endomorphisms of `V ⊗ M`, carry the second of these actions to the first.  It is enough
to see this for the elements of `M` in the image of maps whose ordered product is onto.

## Main results

* `FurtherNotions.ModuliAlgebra.Carries p f`: the endomorphism `p` of `V ⊗ M` carries one action of the
  values of `f` to the other.
* `FurtherNotions.ModuliAlgebra.mul_eq_of_carries`: the equation of a quantum moment map.
* `FurtherNotions.ModuliAlgebra.carries_of_operator`: the condition for the values of a matrix.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {M : C} [MonObj M]

section Past

variable (V : C)

/-- The product of an algebra `M` on `V ⊗ M`, past `V`. -/
def mulPast : M ⊗ (V ⊗ M) ⟶ V ⊗ M :=
  (α_ M V M).inv ≫ (β_ M V).hom ▷ M ≫ (α_ V M M).hom ≫ V ◁ μ[M]

/-- The unit acts past `V` by the identity. -/
theorem one_mulPast : η[M] ▷ (V ⊗ M) ≫ mulPast V = (λ_ (V ⊗ M)).hom := by
  rw [mulPast, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul, braiding_tensorUnit_left]
  monoidal

/-- The product past `V` is an action of `M`. -/
theorem mul_mulPast : μ[M] ▷ (V ⊗ M) ≫ mulPast V =
    (α_ M M (V ⊗ M)).hom ≫ M ◁ mulPast V ≫ mulPast V := by
  calc _ = 𝟙 _ ⊗≫ (μ[M] ▷ V ≫ (β_ M V).hom) ▷ M ⊗≫ V ◁ μ[M] := by
        simp only [mulPast]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (M ⊗ M) V).hom ▷ M ⊗≫ V ◁ (μ[M] ▷ M ≫ μ[M]) := by
        rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (β_ M V).hom ▷ M ⊗≫ ((β_ M V).hom ▷ (M ⊗ M) ≫ (V ⊗ M) ◁ μ[M]) ⊗≫
          V ◁ μ[M] := by
        rw [MonObj.mul_assoc, braiding_tensor_left_hom]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [mulPast]; monoidal

/-- The operator of a matrix through the product past `V` is its operator, carried past `V`. -/
theorem matrixOperator_mulPast {W : C} [HasRightDual W] (x : (Wᘁ : C) ⊗ W ⟶ M) :
    AGS.matrixOperator (mulPast V) x = conjLeft V (mulOperator x) := by
  refine AGS.matrixOperator_eq _ _ ?_
  rw [dualEval_conjLeft, ← AGS.whiskerRight_comp_eq, mulPast, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp]

/-- A product of two maps acts by one after the other. -/
theorem tensorHom_mul_mulPast {A B : C} (f : A ⟶ M) (g : B ⟶ M) :
    ((f ⊗ₘ g) ≫ μ[M]) ▷ (V ⊗ M) ≫ mulPast V =
      (α_ A B (V ⊗ M)).hom ≫ A ◁ (g ▷ (V ⊗ M) ≫ mulPast V) ≫ f ▷ (V ⊗ M) ≫ mulPast V := by
  rw [comp_whiskerRight_assoc, mul_mulPast]
  exact AGS.tensorHom_whiskerRight_comp f g (mulPast V) (mulPast V)

/-- The product of `M` on `V ⊗ M`, past `V` by the inverse braiding. -/
abbrev mulUnder : M ⊗ (V ⊗ M) ⟶ V ⊗ M :=
  @mulPast C _ _ (reverseBraiding C) M _ V

/-- An evaluation next to a strand `Z`, which passes over both of its legs. -/
theorem whiskerLeft_dualEval_braiding (Z : C) {V X W : C} [HasRightDual V] (h : X ⟶ V ⊗ W) :
    Z ◁ dualEval V h = (α_ Z (Vᘁ : C) X).inv ≫ (β_ Z (Vᘁ : C)).hom ▷ X ≫ (α_ (Vᘁ : C) Z X).hom ≫
      dualEval V (Z ◁ h ≫ (α_ Z V W).inv ≫ (β_ Z V).hom ▷ W ≫ (α_ V Z W).hom) := by
  symm
  simp only [dualEval_eq]
  calc _ = 𝟙 _ ⊗≫ ((β_ Z (Vᘁ : C)).hom ▷ X ≫ ((Vᘁ : C) ⊗ Z) ◁ h) ⊗≫
        (Vᘁ : C) ◁ (β_ Z V).hom ▷ W ⊗≫ ε_ V (Vᘁ : C) ▷ (Z ⊗ W) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Z ⊗ (Vᘁ : C)) ◁ h ⊗≫ ((β_ Z (Vᘁ : C)).hom ▷ V ⊗≫
        (Vᘁ : C) ◁ (β_ Z V).hom) ▷ W ⊗≫ ε_ V (Vᘁ : C) ▷ (Z ⊗ W) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ⊗ (Vᘁ : C)) ◁ h ⊗≫ ((β_ Z ((Vᘁ : C) ⊗ V)).hom ≫
        ε_ V (Vᘁ : C) ▷ Z) ▷ W ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_hom]; monoidal
    _ = _ := by
      rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal

end Past

variable {V : C}

/-- The endomorphism `p` of `V ⊗ M` carries the product by the values of `f`, past `V` by
the inverse braiding, to that by the braiding. -/
def Carries (p : V ⊗ M ⟶ V ⊗ M) {A : C} (f : A ⟶ M) : Prop :=
  A ◁ p ≫ f ▷ (V ⊗ M) ≫ mulPast V = f ▷ (V ⊗ M) ≫ mulUnder V ≫ p

/-- The product by the unit is carried. -/
theorem carries_one (p : V ⊗ M ⟶ V ⊗ M) : Carries p η[M] := by
  have h : η[M] ▷ (V ⊗ M) ≫ mulUnder V = (λ_ (V ⊗ M)).hom :=
    @one_mulPast C _ _ (reverseBraiding C) M _ V
  rw [Carries, one_mulPast, ← Category.assoc (η[M] ▷ _), h, leftUnitor_naturality]

/-- If the products by two maps are carried, so is that by their product. -/
theorem Carries.mul {p : V ⊗ M ⟶ V ⊗ M} {A B : C} {f : A ⟶ M} {g : B ⟶ M} (hf : Carries p f)
    (hg : Carries p g) : Carries p ((f ⊗ₘ g) ≫ μ[M]) := by
  have h : ((f ⊗ₘ g) ≫ μ[M]) ▷ (V ⊗ M) ≫ mulUnder V =
      (α_ A B (V ⊗ M)).hom ≫ A ◁ (g ▷ (V ⊗ M) ≫ mulUnder V) ≫ f ▷ (V ⊗ M) ≫ mulUnder V :=
    @tensorHom_mul_mulPast C _ _ (reverseBraiding C) M _ V A B f g
  rw [Carries, tensorHom_mul_mulPast, ← Category.assoc (((f ⊗ₘ g) ≫ μ[M]) ▷ _), h]
  simp only [Category.assoc]
  rw [← hf, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← hg,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- If the products by some maps are carried, so is that by their ordered product. -/
theorem carries_orderedMap {p : V ⊗ M ⟶ V ⊗ M} {F : C} {x : ℕ → (F ⟶ M)} :
    ∀ k, (∀ i < k, Carries p (x i)) → Carries p (orderedMap x k)
  | 0, _ => carries_one p
  | k + 1, h => (carries_orderedMap k fun i hi => h i (hi.trans (Nat.lt_succ_self k))).mul
      (h k (Nat.lt_succ_self k))

/-- If the operator of a matrix carries the product by `M`, the matrix commutes with `M` through the
field goal. -/
theorem mul_eq_of_carries [HasRightDual V] {x : (Vᘁ : C) ⊗ V ⟶ M}
    (h : Carries (mulOperator x) (𝟙 M)) :
    M ◁ x ≫ μ[M] = fieldGoal M V ≫ x ▷ M ≫ μ[M] := by
  set p := mulOperator x
  let e : V ⟶ V ⊗ M := (ρ_ V).inv ≫ V ◁ η[M]
  have hp : x ▷ M ≫ μ[M] = (α_ (Vᘁ : C) V M).hom ≫ dualEval V p := AGS.whiskerRight_comp_eq _ _
  have hx : x = dualEval V (e ≫ p) := by
    have h1 : (ρ_ ((Vᘁ : C) ⊗ V)).inv ≫ ((Vᘁ : C) ⊗ V) ◁ η[M] ≫ x ▷ M ≫ μ[M] = x := by
      rw [whisker_exchange_assoc, MonObj.mul_one]
      simp
    rw [← h1, hp, ← whiskerLeft_dualEval]
    simp only [e]
    monoidal
  have hc : M ◁ p ≫ mulPast V = mulUnder V ≫ p := by
    rwa [Carries, id_whiskerRight, Category.id_comp, Category.id_comp] at h
  have he : M ◁ e ≫ mulUnder V = (β_ V M).inv := by
    have h1 : mulUnder V = (α_ M V M).inv ≫ (β_ V M).inv ▷ M ≫ (α_ V M M).hom ≫ V ◁ μ[M] := rfl
    calc _ = (ρ_ (M ⊗ V)).inv ≫ ((M ⊗ V) ◁ η[M] ≫ (β_ V M).inv ▷ M) ≫ (α_ V M M).hom ≫
          V ◁ μ[M] := by
          rw [h1]; simp only [e]; monoidal
      _ = (ρ_ (M ⊗ V)).inv ≫ (β_ V M).inv ▷ 𝟙_ C ≫ (α_ V M (𝟙_ C)).hom ≫
          V ◁ (M ◁ η[M] ≫ μ[M]) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [MonObj.mul_one]; monoidal
  calc M ◁ x ≫ μ[M] = (α_ M (Vᘁ : C) V).inv ≫ (β_ M (Vᘁ : C)).hom ▷ V ≫
        (α_ (Vᘁ : C) M V).hom ≫ dualEval V (M ◁ e ≫ M ◁ p ≫ mulPast V) := by
        rw [hx, whiskerLeft_dualEval_braiding]
        simp only [Category.assoc, dualEval_comp, MonoidalCategory.whiskerLeft_comp, mulPast]
    _ = _ := by
        rw [hc, reassoc_of% he, hp, fieldGoal, ← whiskerLeft_dualEval]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The product by a matrix is carried when its operator, past `V`, is. -/
theorem carries_of_operator {W : C} [HasRightDual W] {p : V ⊗ M ⟶ V ⊗ M} {f : (Wᘁ : C) ⊗ W ⟶ M}
    (h : W ◁ p ≫ conjLeft V (mulOperator f) =
      @conjLeft C _ _ (reverseBraiding C) V W W M M (mulOperator f) ≫ W ◁ p) : Carries p f := by
  have h1 := AGS.whiskerRight_comp_eq (mulPast V) f
  have h2 := AGS.whiskerRight_comp_eq (mulUnder V) f
  rw [matrixOperator_mulPast] at h1
  have h3 : AGS.matrixOperator (mulUnder V) f =
      @conjLeft C _ _ (reverseBraiding C) V W W M M (mulOperator f) :=
    @matrixOperator_mulPast C _ _ (reverseBraiding C) M _ V W _ f
  rw [Carries, h1, ← Category.assoc (f ▷ _), h2, h3, Category.assoc, dualEval_comp, ← h,
    ← whiskerLeft_dualEval, associator_naturality_right_assoc]

/-- The product by a map of the coend is carried when those by its matrices are. -/
theorem carries_of_legs [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C}
    {p : V ⊗ M ⟶ V ⊗ M} {j : F.X ⟶ M}
    (h : ∀ (W : C) [HasRightDual W], Carries p (F.ι W ≫ j)) : Carries p j := by
  refine F.whiskerRight_hom_ext _ fun W _ => ?_
  have := h W
  rwa [Carries, comp_whiskerRight_assoc, comp_whiskerRight_assoc, whisker_exchange_assoc] at this

end FurtherNotions.ModuliAlgebra
