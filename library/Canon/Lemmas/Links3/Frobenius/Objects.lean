import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Published3.Frobenius.ModuleObject

/-!
# Frobenius objects in categories of modules

* `Published3.Frobenius.zigzag_left`, `Published3.Frobenius.zigzag_right`: the composites `η ≫ Δ`
  and `μ ≫ ε` of a Frobenius object satisfy the two zigzag identities.
* Three examples: `Published3.Frobenius.pairObj`, the algebra `ℚ × ℚ` with the sum of the
  coordinates; `Published3.Frobenius.matrixObj k`, the `2 × 2` matrices with the trace; and
  `Published3.Frobenius.shearObj k`, the `2 × 2` matrices with the counit `a ↦ tr (a u)` for the
  matrix `u = !![1, 1; 0, 1]`, which is no trace.
-/

namespace Published3.Frobenius

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

universe v u

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [FrobeniusObj X]

/-- First zigzag identity of the copairing `η ≫ Δ` and the pairing `μ ≫ ε` of a Frobenius object. -/
theorem zigzag_left :
    (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) = (λ_ X).hom ≫ (ρ_ X).inv :=
  calc
    _ = η[X] ▷ X ≫ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]) ≫ X ◁ ε[X] := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (η[X] ▷ X ≫ μ[X]) ≫ Δ[X] ≫ X ◁ ε[X] := by
      rw [← FrobeniusObj.mul_comul X, Category.assoc, Category.assoc]
    _ = _ := by rw [MonObj.one_mul, ComonObj.comul_counit]

/-- Second zigzag identity of the copairing `η ≫ Δ` and the pairing `μ ≫ ε` of a Frobenius
object. -/
theorem zigzag_right :
    X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv :=
  calc
    _ = X ◁ η[X] ≫ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ≫ ε[X] ▷ X := by
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (X ◁ η[X] ≫ μ[X]) ≫ Δ[X] ≫ ε[X] ▷ X := by
      rw [← FrobeniusObj.mul_comul' X, Category.assoc, Category.assoc]
    _ = _ := by rw [MonObj.mul_one, ComonObj.counit_comul]

end Category

section Modules

variable (k : Type u) [CommRing k]

/-- The algebra `ℚ × ℚ` with the counit `(a, b) ↦ a + b`. -/
noncomputable abbrev pairObj : FrobeniusObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  haveI := FrobeniusAlgebra.prodSelf ℚ
  FrobeniusAlgebra.toFrobeniusObj ℚ (ℚ × ℚ)

/-- The algebra of `2 × 2` matrices with the trace as counit. -/
noncomputable abbrev matrixObj : FrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) :=
  letI := Frobenius.matrixCoalgebra k (Fin 2)
  haveI : FrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FrobeniusAlgebra.toFrobeniusObj k (Matrix (Fin 2) (Fin 2) k)

/-- The algebra of `2 × 2` matrices with the counit `a ↦ tr (a u)`, `u = !![1, 1; 0, 1]`. -/
noncomputable abbrev shearObj : FrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) :=
  letI := Frobenius.twistedMatrixCoalgebra k (Fin 2) (Frobenius.MatrixWitness.shear k)
  haveI : FrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  FrobeniusAlgebra.toFrobeniusObj k (Matrix (Fin 2) (Fin 2) k)

/-- In the `2 × 2` matrices with the trace, the comultiplication followed by the multiplication
sends the identity matrix to twice itself. -/
theorem matrixObj_comul_mul_one :
    letI := matrixObj k
    (Δ[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)] ≫
      μ[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)]).hom (1 : Matrix (Fin 2) (Fin 2) k) =
        2 • (1 : Matrix (Fin 2) (Fin 2) k) :=
  Frobenius.mul'_comul_one_matrix k (Fin 2)

/-- The counit `a ↦ tr (a u)`, `u = !![1, 1; 0, 1]`, of the `2 × 2` matrices over a nontrivial ring
is no trace: it is `1` on `E₁₀ E₀₀` and `0` on `E₀₀ E₁₀`. -/
theorem exists_shearObj_counit_mul_ne [Nontrivial k] :
    ∃ a b : Matrix (Fin 2) (Fin 2) k, Matrix.trace (a * b * !![1, 1; 0, 1]) ≠
      Matrix.trace (b * a * !![1, 1; 0, 1]) :=
  ⟨Matrix.single 1 0 1, Matrix.single 0 0 1, by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]⟩

end Modules

end Published3.Frobenius
