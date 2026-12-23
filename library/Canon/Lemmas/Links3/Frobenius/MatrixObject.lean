import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Canon.Lemmas.Links3.Frobenius.Objects
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The knowledgeable Frobenius algebra of the two by two matrices

A symmetric Frobenius object in which the comultiplication, the flip and the multiplication compose
to the counit followed by the unit is a knowledgeable Frobenius algebra over the unit object.  The
rational `2 × 2` matrices with the trace are one.

## Main definitions

* `Published3.KnowledgeableFrobenius.overUnit`.
* `Published3.KnowledgeableFrobenius.matrixObject`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped TensorProduct

universe v u

namespace Published3.KnowledgeableFrobenius

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A Frobenius object `A` in which the comultiplication, the flip and the multiplication compose to
the counit followed by the unit satisfies the knowledgeable equations over the unit object, with its
unit and its counit as structure maps. -/
theorem isKnowledgeable_overUnit (A : C) [FrobeniusObj A]
    (h : Δ[A] ≫ (β_ A A).hom ≫ μ[A] = ε[A] ≫ η[A]) :
    @IsKnowledgeable C _ _ _ A (𝟙_ C) _ FrobeniusObj.instTensorUnit η[A] ε[A] :=
  letI : FrobeniusObj (𝟙_ C) := FrobeniusObj.instTensorUnit
  { toIsMonHom :=
      { one_hom := Category.id_comp _
        mul_hom := by
          change (λ_ (𝟙_ C)).hom ≫ η[A] = _
          rw [tensorHom_def', Category.assoc, MonObj.one_mul, ← leftUnitor_naturality] }
    knowledge := by
      rw [BraidedCategory.braiding_naturality_left_assoc, MonObj.one_mul, MonObj.mul_one]
      simp
    duality := by
      rw [MonObj.one_mul_assoc]
      change 𝟙_ C ◁ ε[A] ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = _
      simp
    cardy := h }

/-- The knowledgeable Frobenius algebra `(A, 𝟙, η, ε)` of a symmetric Frobenius object `A` in which
the comultiplication, the flip and the multiplication compose to the counit followed by the unit. -/
abbrev overUnit (A : C) [FrobeniusObj A] [IsSymmetricFrobeniusObj A]
    (h : Δ[A] ≫ (β_ A A).hom ≫ μ[A] = ε[A] ≫ η[A]) : KnowledgeableFrobenius C where
  A := A
  C := 𝟙_ C
  frobC := FrobeniusObj.instTensorUnit
  commC := (CommFrob.unit C).comm
  ι := η[A]
  ιStar := ε[A]
  isKnowledgeable := isKnowledgeable_overUnit A h

end General

section Matrices

/-- Multiplying the flipped legs of the comultiplication of a `2 × 2` matrix gives its trace. -/
theorem matrix_cardy :
    (Frobenius.matrixObj ℚ).comul ≫ (β_ _ _).hom ≫ (Frobenius.matrixObj ℚ).mul =
      (Frobenius.matrixObj ℚ).counit ≫ (Frobenius.matrixObj ℚ).one := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : Matrix (Fin 2) (Fin 2) ℚ) => ?_)
  have h : (Frobenius.matrixObj ℚ).comul.hom a = ∑ p : Fin 2 × Fin 2,
      (a * Matrix.single p.1 p.2 1) ⊗ₜ[ℚ] (Matrix.single p.2 p.1 1 : Matrix (Fin 2) (Fin 2) ℚ) :=
    Frobenius.copairingComul_apply _ _ _ a
  change (Frobenius.matrixObj ℚ).mul.hom ((β_ (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) _).hom.hom
    ((Frobenius.matrixObj ℚ).comul.hom a)) = algebraMap ℚ _ a.trace
  rw [h, map_sum, map_sum]
  change ∑ p : Fin 2 × Fin 2, (Matrix.single p.2 p.1 1 : Matrix (Fin 2) (Fin 2) ℚ) *
    (a * Matrix.single p.1 p.2 1) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.algebraMap_matrix_apply]

/-- The knowledgeable Frobenius algebra of the rational `2 × 2` matrices over the scalars, with the
trace as open form and as open-to-closed map. -/
noncomputable abbrev matrixObject : KnowledgeableFrobenius (ModuleCat.{0} ℚ) :=
  letI := Frobenius.matrixObj ℚ
  haveI : IsSymmetricFrobeniusObj (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
    ⟨(@ModuleCat.braiding_mul_counit_iff ℚ _ (Matrix (Fin 2) (Fin 2) ℚ) _ _
      (_root_.Frobenius.matrixCoalgebra ℚ (Fin 2))).2 fun a b => Matrix.trace_mul_comm a b⟩
  overUnit (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) matrix_cardy

end Matrices

end Published3.KnowledgeableFrobenius
