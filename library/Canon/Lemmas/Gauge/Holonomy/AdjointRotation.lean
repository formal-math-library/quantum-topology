/-
The adjoint rotation of an element of `SU(2)`.
-/
import Canon.Lemmas.Gauge.TorsionExistence.LocalFrames
import Canon.Lemmas.Gauge.ClassicalGroupTopology

/-!
# The adjoint rotation

In the orthonormal basis `Gauge.suTwoFrame` of the Lie algebra of `SU(2)` the conjugation by an
element of `SU(2)` is a rotation of space.

## Main definitions and results

* `Gauge.adjointMatrix`: the matrix of `Y ↦ a Y a*` in the basis `suTwoFrame`.
* `Gauge.adjointRotation`: the homomorphism from `SU(2)` to `SO(3)`.
* `Gauge.adjointRepresentation`: the same homomorphism with values in `GL(3, ℝ)`.
* `Gauge.traceForm_suTwoFrame_conj`: the coordinates of a conjugate.
-/

namespace Gauge

open scoped Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup specialOrthogonalGroup)
open IsReidemeisterTorsion

noncomputable section

/-- The matrix, in the basis `suTwoFrame`, of the conjugation `Y ↦ a Y a*` of the Lie algebra of
`SU(2)`. -/
def adjointMatrix (a : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => traceForm 2 (suTwoFrame i) (a * suTwoFrame j * star a)

/-- The frame `suTwoFrame` is orthonormal and complete for the form `-Re tr (X Y)`. -/
theorem sum_traceForm_suTwoFrame_smul {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))) :
    ∑ i, traceForm 2 (suTwoFrame i) Y • suTwoFrame i = Y := by
  simpa using (suTwoFrame_conj (g := 1) (by simp) (by simp)).2.2 Y hY

/-- The coordinates of a conjugate are the adjoint matrix times the coordinates. -/
theorem traceForm_suTwoFrame_conj (a : Matrix (Fin 2) (Fin 2) ℂ) {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))) (i : Fin 3) :
    traceForm 2 (suTwoFrame i) (a * Y * star a) =
      ∑ k, adjointMatrix a i k * traceForm 2 (suTwoFrame k) Y := by
  conv_lhs => rw [← sum_traceForm_suTwoFrame_smul hY]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul,
    smul_eq_mul, adjointMatrix, Matrix.of_apply, mul_comm]

/-- Conjugates of the vectors of the Lie algebra of `SU(2)` stay in it. -/
theorem conj_suTwoFrame_mem_span (a : specialUnitaryGroup (Fin 2) ℂ) (j : Fin 3) :
    (a : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j * star (a : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.1 a.2).1
  simpa using (suTwoFrame_conj (g := star (a : Matrix (Fin 2) (Fin 2) ℂ))
    (by simpa using Matrix.mem_unitaryGroup_iff'.1 h)
    (by simpa using Matrix.mem_unitaryGroup_iff.1 h)).1 j

/-- The adjoint matrices of a product. -/
theorem adjointMatrix_mul (a b : specialUnitaryGroup (Fin 2) ℂ) :
    adjointMatrix (a * b : specialUnitaryGroup (Fin 2) ℂ) = adjointMatrix a * adjointMatrix b := by
  ext i j
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (traceForm_suTwoFrame_conj _ (conj_suTwoFrame_mem_span b j) i)
  simp only [adjointMatrix, Matrix.of_apply, Submonoid.coe_mul, star_mul, mul_assoc]

/-- The adjoint matrix of the identity. -/
theorem adjointMatrix_one : adjointMatrix 1 = 1 := by
  ext i j
  rw [adjointMatrix, Matrix.of_apply, traceForm_apply, star_one, one_mul, mul_one,
    ← Complex.neg_re, suTwoFrame_orthonormal, Matrix.one_apply]
  split_ifs <;> simp

/-- The adjoint matrix of the adjoint is the transpose. -/
theorem adjointMatrix_star (a : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMatrix (star a) = (adjointMatrix a)ᵀ := by
  ext i j
  simp only [adjointMatrix, Matrix.of_apply, Matrix.transpose_apply, star_star, traceForm_apply]
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc,
    Matrix.trace_mul_comm (a * suTwoFrame i * star a) (suTwoFrame j)]

/-- The adjoint matrix of an element of `SU(2)` is orthogonal. -/
theorem adjointMatrix_mul_transpose (a : specialUnitaryGroup (Fin 2) ℂ) :
    adjointMatrix a * (adjointMatrix a)ᵀ = 1 := by
  rw [← adjointMatrix_star, ← adjointMatrix_one]
  have h := adjointMatrix_mul a a⁻¹
  rw [mul_inv_cancel] at h
  exact h.symm

/-- The adjoint matrix of an element of `SU(2)` has determinant one. -/
theorem det_adjointMatrix (a : specialUnitaryGroup (Fin 2) ℂ) : (adjointMatrix a).det = 1 := by
  have hsq : ∀ b : specialUnitaryGroup (Fin 2) ℂ,
      (adjointMatrix b).det = 1 ∨ (adjointMatrix b).det = -1 := fun b => by
    have h := congrArg Matrix.det (adjointMatrix_mul_transpose b)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.1 h
  have hc : Continuous fun b : specialUnitaryGroup (Fin 2) ℂ => (adjointMatrix b).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (traceForm 2 (suTwoFrame i)).continuous_of_finiteDimensional.comp
      ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star)
  have := simplyConnectedSpace_specialUnitaryGroup_two
  refine (hsq a).resolve_right fun ha => ?_
  obtain ⟨b, hb⟩ := intermediate_value_univ a 1 hc
    (show (0 : ℝ) ∈ Set.Icc (adjointMatrix a).det (adjointMatrix _).det by
      rw [ha, Submonoid.coe_one, adjointMatrix_one, Matrix.det_one]; norm_num)
  simp only at hb
  rcases hsq b with h | h <;> rw [h] at hb <;> norm_num at hb

/-- **The adjoint rotation.**  The homomorphism from `SU(2)` to `SO(3)` given by conjugation, in
the basis `suTwoFrame`. -/
def adjointRotation :
    specialUnitaryGroup (Fin 2) ℂ →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun a := ⟨adjointMatrix a, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (adjointMatrix_mul_transpose a),
      det_adjointMatrix a⟩⟩
  map_one' := Subtype.ext adjointMatrix_one
  map_mul' a b := Subtype.ext (adjointMatrix_mul a b)

/-- The adjoint representation of `SU(2)` in `GL(3, ℝ)`. -/
def adjointRepresentation :
    specialUnitaryGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ((specialOrthogonalGroup (Fin 3) ℝ).subtype.comp adjointRotation).toHomUnits

/-- The matrix of the adjoint representation. -/
theorem coe_adjointRepresentation (a : specialUnitaryGroup (Fin 2) ℂ) :
    (adjointRepresentation a : Matrix (Fin 3) (Fin 3) ℝ) = adjointMatrix a :=
  rfl

end

end Gauge
