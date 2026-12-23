/-
The embedding of the quaternions in the complex two-by-two matrices.
-/
import Canon.Lemmas.Gauge.SU2
import Mathlib.Analysis.Quaternion

/-!
# The matrix of a quaternion

The real algebra of quaternions embeds in the algebra of complex `2 × 2` matrices; the unit
quaternions are carried onto `SU(2)` and the quaternions with zero real part onto its Lie
algebra.

## Main definitions

* `Quaternion.toMatrix`: the embedding, a homomorphism of real algebras.
* `Quaternion.toMatrixCLM`, `Quaternion.toMatrixStarCLM`: the embedding, and the embedding
  composed with the conjugation, as continuous linear maps.

## Main results

* `Quaternion.toMatrix_mem_specialUnitaryGroup`: the matrix of a unit quaternion is in `SU(2)`.
* `Quaternion.toMatrix_mem_lieAlgebra`: the matrix of a quaternion with zero real part is in the
  Lie algebra of `SU(2)`.
* `Quaternion.toMatrix_injective`: the embedding is injective.
-/

open Matrix
open scoped Quaternion Matrix.Norms.L2Operator

noncomputable section

namespace Quaternion

/-- The matrix of a quaternion: the embedding of the real algebra of quaternions in the complex
`2 × 2` matrices which sends `i`, `j`, `k` to the matrices with rows `(i, 0), (0, -i)`,
`(0, 1), (-1, 0)` and `(0, i), (i, 0)`. -/
def toMatrix : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun q => !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
        -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I]
      map_add' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;>
        · apply Complex.ext <;> simp <;> ring
      map_smul' := fun c q => by
        ext i j
        fin_cases i <;> fin_cases j <;>
        · apply Complex.ext <;> simp }
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · apply Complex.ext <;> simp)
    (fun p q => by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

/-- The entries of the matrix of a quaternion. -/
theorem toMatrix_apply (q : ℍ[ℝ]) :
    toMatrix q = !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
        -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I] :=
  rfl

/-- The matrix of the conjugate of a quaternion is the conjugate transpose of its matrix. -/
theorem toMatrix_star (q : ℍ[ℝ]) : toMatrix (star q) = star (toMatrix q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · apply Complex.ext <;> simp [toMatrix_apply, Matrix.star_apply]

/-- The determinant of the matrix of a quaternion is the square of its norm. -/
theorem det_toMatrix (q : ℍ[ℝ]) : (toMatrix q).det = ((normSq q : ℝ) : ℂ) := by
  rw [toMatrix_apply, Matrix.det_fin_two_of, Quaternion.normSq_def']
  push_cast
  linear_combination (-(q.imI : ℂ) ^ 2 - (q.imK : ℂ) ^ 2) * Complex.I_sq

/-- The matrix of a quaternion of norm one lies in `SU(2)`. -/
theorem toMatrix_mem_specialUnitaryGroup {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    toMatrix q ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hn : normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [← toMatrix_star, ← map_mul, Quaternion.self_mul_star, hn]
    simp
  · rw [det_toMatrix, hn]
    simp

/-- The matrix of a quaternion with zero real part is the matrix of `su(2)` with the same
coordinates. -/
theorem toMatrix_eq_su2Mat {q : ℍ[ℝ]} (hq : q.re = 0) :
    toMatrix q = SU2Rep.su2Mat q.imI q.imJ q.imK := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · apply Complex.ext <;> simp [toMatrix_apply, SU2Rep.su2Mat, hq]

/-- The matrix of a quaternion with zero real part lies in the Lie algebra of `SU(2)`. -/
theorem toMatrix_mem_lieAlgebra {q : ℍ[ℝ]} (hq : q.re = 0) :
    toMatrix q ∈ Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [toMatrix_eq_su2Mat hq]
  exact Gauge.su2Mat_mem_lieAlgebra _ _ _

/-- A quaternion is determined by its matrix. -/
theorem toMatrix_injective : Function.Injective toMatrix := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [toMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have h1 := congrArg Complex.re h00
  have h2 := congrArg Complex.im h00
  have h3 := congrArg Complex.re h01
  have h4 := congrArg Complex.im h01
  simp at h1 h2 h3 h4
  exact Quaternion.ext p q h1 h2 h3 h4

/-- The trace of the matrix of a quaternion is twice its real part. -/
theorem trace_toMatrix (q : ℍ[ℝ]) : (toMatrix q).trace = ((2 * q.re : ℝ) : ℂ) := by
  rw [toMatrix_apply, Matrix.trace_fin_two_of]
  push_cast
  ring

/-- The matrix of a quaternion, as a continuous linear map. -/
def toMatrixCLM : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap toMatrix.toLinearMap

/-- The matrix of the conjugate of a quaternion, as a continuous linear map. -/
def toMatrixStarCLM : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => toMatrix (star q)
      map_add' := fun p q => by rw [star_add, map_add]
      map_smul' := fun c q => by
        rw [Quaternion.star_smul, map_smul]
        simp }

end Quaternion

end
