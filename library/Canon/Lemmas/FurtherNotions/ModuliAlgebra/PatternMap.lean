import Canon.Lemmas.AGS.GenusAction

/-!
# Maps of the coend algebra into an algebra

Let `F` be the coend algebra of a braided category and `M` an algebra in the category.  A map
`F ⟶ M` is a family of matrices with entries in `M`, one for every object with a dual.  A matrix
acts on `V ⊗ M` by multiplication.

## Main results

* `FurtherNotions.ModuliAlgebra.orderedMap`: the ordered product of maps into an algebra.
* `FurtherNotions.ModuliAlgebra.mulOperator`: the operator of a matrix.
* `FurtherNotions.ModuliAlgebra.mul_comp_of_tensor`: multiplicative operators respect the product.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The ordered product of maps `x 0, x 1, …` into an algebra. -/
def orderedMap {F M : C} [MonObj M] (x : ℕ → (F ⟶ M)) :
    (k : ℕ) → (GluingPattern.tensorPow F k ⟶ M)
  | 0 => η[M]
  | k + 1 => (orderedMap x k ⊗ₘ x k) ≫ μ[M]

/-- A map into an algebra is determined by its multiplication. -/
theorem eq_of_whiskerRight_mul {A M : C} [MonObj M] {f g : A ⟶ M}
    (h : f ▷ M ≫ μ[M] = g ▷ M ≫ μ[M]) : f = g := by
  have key : ∀ k : A ⟶ M, (ρ_ A).inv ≫ A ◁ η[M] ≫ k ▷ M ≫ μ[M] = k := fun k => by
    rw [whisker_exchange_assoc, MonObj.mul_one]
    simp
  rw [← key f, h, key]

/-- The operator on `V ⊗ M` of a matrix with entries in an algebra `M`: the multiplication
by the matrix. -/
abbrev mulOperator {M : C} [MonObj M] {V : C} [HasRightDual V] (x : (Vᘁ : C) ⊗ V ⟶ M) :
    V ⊗ M ⟶ V ⊗ M :=
  AGS.matrixOperator μ[M] x

/-- The operator of a matrix in a map of `F` is that of the action through this map. -/
theorem matrixOperator_whiskerRight {A M W : C} (y : A ⟶ M) (act : M ⊗ W ⟶ W) {V : C}
    [HasRightDual V] (x : (Vᘁ : C) ⊗ V ⟶ A) :
    AGS.matrixOperator (y ▷ W ≫ act) x = AGS.matrixOperator act (x ≫ y) := by
  simp only [AGS.matrixOperator, comp_whiskerRight, Category.assoc]

variable [BraidedCategory C] {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- An action of `F` whose operators are multiplicative respects the product of `F`. -/
theorem mul_comp_of_tensor {W : C} {act : F.X ⊗ W ⟶ W}
    (h : ∀ (U V : C) [HasRightDual U] [HasRightDual V],
      @AGS.matrixOperator C _ _ F.X W W act (U ⊗ V) hasRightDualTensor
          (@CoendAlgebra.ι C _ _ _ F (U ⊗ V) hasRightDualTensor) =
        (α_ U V W).hom ≫ (U ◁ AGS.matrixOperator act (F.ι V) ≫
          conjLeft V (AGS.matrixOperator act (F.ι U))) ≫ (α_ U V W).inv) :
    F.mul ▷ W ≫ act = (α_ F.X F.X W).hom ≫ F.X ◁ act ≫ act := by
  refine AGS.tensor_whiskerRight_hom_ext F fun U V _ _ => ?_
  rw [AGS.leg_comp_leg, ← comp_whiskerRight_assoc, F.mul_ι]
  have key := congrArg (fun k => k ≫ dualEval V (dualEval U (U ◁ AGS.matrixOperator act (F.ι V) ≫
    conjLeft V (AGS.matrixOperator act (F.ι U))))) (AGS.coendBraid_eq_legShuffle U V W)
  erw [comp_whiskerRight, Category.assoc,
    @AGS.whiskerRight_comp_eq C _ _ F.X W W act (U ⊗ V) hasRightDualTensor, h U V]
  erw [← whiskerLeft_dualEval, dualEval_tensor]
  simp only [AGS.legBracket, Category.assoc] at key ⊢
  exact key

end FurtherNotions.ModuliAlgebra
