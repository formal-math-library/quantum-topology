/-
The split Casimir operator of the cross product in coordinates.
-/
import Canon.Lemmas.Links2.LieSuper.OspVogel
import Canon.LieSuper.Constructions
import Canon.Published2.LieSuper.OfLieAlgebra
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The split Casimir operator of the cross product

The Lie algebra `ℚ³` with the cross product, a form of `sl(2)`, as a Lie superalgebra without odd
elements, the dot product as its invariant form, and its split Casimir operator in coordinates.

## Main definitions

* `Published2.LieSuper.crossSuper`: the Lie superalgebra.
* `Published2.LieSuper.dotForm`: the dot product.
* `Published2.LieSuper.lineSuper`: the abelian Lie algebra `ℚ`, which the multiplication metrizes.
-/

open scoped TensorProduct Matrix
open Module Polynomial

namespace Published2.LieSuper

/-- The space `ℚ³` with the cross product, as a Lie superalgebra without odd elements. -/
def crossSuper : LieSuperalgebraB ℚ (Fin 3 → ℚ) :=
  letI := Cross.lieRing (R := ℚ)
  letI : LieAlgebra ℚ (Fin 3 → ℚ) :=
    { lie_smul := fun c x y => LinearMap.map_smul (crossProduct x) c y }
  ofLieAlgebra ℚ (Fin 3 → ℚ)

theorem crossSuper_bracket (x y : Fin 3 → ℚ) : crossSuper.bracket x y = x ⨯₃ y :=
  rfl

theorem crossSuper_part (i : ZMod 2) : crossSuper.part i = if i = 0 then ⊤ else ⊥ :=
  rfl

/-- The dot product on `ℚ³`. -/
def dotForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (· ⬝ᵥ ·) add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

theorem dotForm_apply (x y : Fin 3 → ℚ) : dotForm x y = x ⬝ᵥ y :=
  rfl

theorem isMetrized_dotForm : crossSuper.IsMetrized dotForm where
  nondegenerate := ⟨fun x h => dotProduct_eq_zero x h, fun y h => dotProduct_eq_zero y fun x => by
    rw [dotProduct_comm]; exact h x⟩
  even := fun x _ y hy => by
    have hy : y = 0 := by simpa [crossSuper_part] using hy
    simp [hy]
  supersymmetric := fun i j x y hx hy => by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simp [dotForm_apply, dotProduct_comm]
    · have hx : x = 0 := by simpa [crossSuper_part] using hx
      simp [hx]
  invariant := fun x y z => by
    rw [dotForm_apply, dotForm_apply, crossSuper_bracket, crossSuper_bracket, dotProduct_comm,
      triple_product_permutation]

/-- The standard basis of `ℚ³`. -/
noncomputable def crossBasis : crossSuper.HomogeneousBasis (Fin 3) where
  basis := Pi.basisFun ℚ (Fin 3)
  degree := 0
  mem_part i := by simp [crossSuper_part]

theorem dualBasis_crossBasis (i : Fin 3) :
    dotForm.dualBasis isMetrized_dotForm.nondegenerate crossBasis.basis i = Pi.single i 1 := by
  have hB := isMetrized_dotForm.nondegenerate
  refine sub_eq_zero.1 (hB.1 _ fun Y => ?_)
  suffices h : dotForm (dotForm.dualBasis hB crossBasis.basis i) = dotForm (Pi.single i 1) by
    rw [map_sub, h, sub_self, LinearMap.zero_apply]
  refine crossBasis.basis.ext fun j => ?_
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  simp [crossBasis, dotForm_apply, Pi.single_apply]

theorem toMatrix'_crossSuper (v : Fin 3 → ℚ) : LinearMap.toMatrix' (crossSuper.bracket v) =
    !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, crossSuper_bracket, cross_apply]

/-- The split Casimir operator: the matrix `M` of a tensor goes to `tr M - Mᵀ`. -/
theorem tensorMatrix_splitCasimir_cross (t : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) :
    tensorMatrix (splitCasimir isMetrized_dotForm crossSuper.isCompl crossSuper.bracket
      crossSuper.bracket t) = (tensorMatrix t).trace • 1 - (tensorMatrix t).transpose := by
  rw [splitCasimir_eq_sum _ _ _ _ crossBasis, LinearMap.sum_apply, map_sum, Fin.sum_univ_three]
  have hb : ∀ i, crossBasis.basis i = Pi.single i 1 := fun i => by simp [crossBasis]
  have hd : ∀ i, crossBasis.degree i = 0 := fun _ => rfl
  simp only [tensorMatrix_map, dualBasis_crossBasis, hb, hd, ZMod.val_zero, pow_zero, mul_one,
    toMatrix'_crossSuper]
  generalize tensorMatrix t = M
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;> ring

theorem tensorMatrix_casimirTensor_cross :
    tensorMatrix (LieAlgebra.casimirTensor dotForm.flip) = 1 := by
  rw [casimirTensor_flip_eq_sum isMetrized_dotForm.nondegenerate crossBasis.basis, map_sum,
    Fin.sum_univ_three]
  simp only [tensorMatrix_tmul, dualBasis_crossBasis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossBasis, Matrix.vecMulVec_apply]

theorem supertrace_crossSuper (x y : Fin 3 → ℚ) :
    crossSuper.supertrace (crossSuper.bracket x * crossSuper.bracket y) = -2 * dotForm x y := by
  have hp : crossSuper.parityOperator = 1 := LinearMap.ext fun v => by
    simpa using LieSuper.parityOperator_apply_of_mem crossSuper.part crossSuper.isCompl
      (i := 0) (x := v) (by simp [crossSuper_part])
  have h : crossSuper.supertrace (crossSuper.bracket x * crossSuper.bracket y) = Matrix.trace
      (LinearMap.toMatrix' (crossSuper.parityOperator * (crossSuper.bracket x * crossSuper.bracket y))) := by
    rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace]
    rfl
  rw [h, hp, one_mul, LinearMap.toMatrix'_mul, toMatrix'_crossSuper, toMatrix'_crossSuper]
  simp [Matrix.trace, Fin.sum_univ_three, dotForm_apply, dotProduct]
  ring

/-- The abelian Lie algebra `ℚ` as a Lie superalgebra. -/
def lineSuper : LieSuperalgebraB ℚ ℚ :=
  .abelian (fun i => if i = 0 then ⊤ else ⊥) (by simpa using isCompl_top_bot)

/-- The multiplication as a bilinear form. -/
def lineForm : LinearMap.BilinForm ℚ ℚ :=
  LinearMap.mul ℚ ℚ

theorem lineForm_apply (x y : ℚ) : lineForm x y = x * y :=
  rfl

theorem isMetrized_lineSuper : lineSuper.IsMetrized lineForm where
  nondegenerate := ⟨fun x h => by simpa [lineForm_apply] using h 1,
    fun y h => by simpa [lineForm_apply] using h 1⟩
  even := fun x _ y hy => by
    have hy : y = 0 := by simpa [lineSuper, LieSuperalgebraB.abelian] using hy
    simp [hy]
  supersymmetric := fun i j x y hx hy => by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simp [lineForm_apply, mul_comm]
    · have hx : x = 0 := by simpa [lineSuper, LieSuperalgebraB.abelian] using hx
      simp [hx]
  invariant := fun x y z => by simp [lineSuper, LieSuperalgebraB.abelian]

/-- The split Casimir operator of an abelian Lie algebra is zero. -/
theorem splitCasimir_lineSuper : splitCasimir isMetrized_lineSuper lineSuper.isCompl
    lineSuper.bracket lineSuper.bracket = 0 := by
  simp [splitCasimir, lineSuper, LieSuperalgebraB.abelian]

theorem casimirTensor_line :
    LieAlgebra.casimirTensor lineForm.flip = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  have hB := isMetrized_lineSuper.nondegenerate
  have h := LinearMap.BilinForm.apply_dualBasis_left hB (Basis.singleton (Fin 1) ℚ) 0 0
  rw [casimirTensor_flip_eq_sum hB (Basis.singleton (Fin 1) ℚ), Fin.sum_univ_one]
  simp [lineForm_apply] at h ⊢
  rw [h]

end Published2.LieSuper
