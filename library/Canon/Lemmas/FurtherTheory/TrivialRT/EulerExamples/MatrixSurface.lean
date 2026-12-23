import Canon.DefectTQFT.TrivialRT.Labels
import Canon.Lemmas.DefectTQFT.MatrixFrobenius
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Surfaces with matrix algebras

## Main definitions

* `FurtherTheory.EulerExamples.matrixSurface n c`: the rational `n × n` matrices with the
  insertion `c`.
* `FurtherTheory.EulerExamples.matrixLine n c`: the column vectors on a line at its boundary.
* `FurtherTheory.EulerExamples.signLine`: a line between two equal surfaces whose exchange is `-1`.
-/

open DefectTQFT

noncomputable section

namespace FurtherTheory.EulerExamples

variable (n : ℕ) [NeZero n] (c : ℚˣ)

/-- The rational `n × n` matrices with a scalar as insertion. -/
def matrixSurface : SurfaceLabel ℚ where
  carrier := Matrix (Fin n) (Fin n) ℚ
  frobenius := MatrixModel.matrixFrobenius ℚ n (NeZero.ne _)
  mul_copairing := MatrixModel.mul_matrixFrobenius_copairing ℚ n (NeZero.ne _)
  euler := Units.map (algebraMap ℚ (Subalgebra.center ℚ (Matrix (Fin n) (Fin n) ℚ))).toMonoidHom c
  source := 1
  target := 1

theorem counit_euler_pow_matrixSurface (m : ℕ) (x : (matrixSurface n c).carrier) :
    (matrixSurface n c).frobenius.counit ((matrixSurface n c).euler ^ m * x) =
      (c : ℚ) ^ m * (n * Matrix.trace (show Matrix (Fin n) (Fin n) ℚ from x)) := by
  have h (r : ℚ) (x : Matrix (Fin n) (Fin n) ℚ) :
      (n : ℚ) • Matrix.trace (algebraMap ℚ (Matrix (Fin n) (Fin n) ℚ) r ^ m * x) =
        r ^ m * (n * x.trace) := by
    rw [← map_pow, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact h c x

/-- The column vectors on a line at which one surface with the matrices ends. -/
def matrixLine : LineMultimodule ℚ where
  size := 1
  sheet _ := .mk (matrixSurface n c) 1
  bulk := 1
  bulk_eq _ _ := rfl
  after_eq _ := rfl
  carrier := Fin n → ℚ
  act _ := (Matrix.toLin' : Matrix (Fin n) (Fin n) ℚ ≃ₗ[ℚ] _).toLinearMap
  act_one _ := Matrix.toLin'_one
  act_mul _ a b := Matrix.toLin'_mul a b
  act_comm _ _ h := absurd (Subsingleton.elim _ _) h
  rotate _ _ := .refl _ _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ _ _ _ h _ := by
    obtain rfl := eq_of_heq h
    rfl

/-- The rational numbers on a line between two surfaces with the rational numbers, where the
exchange of the surfaces is the sign. -/
def signLine : LineMultimodule ℚ where
  size := 2
  sheet _ := .mk (matrixSurface 1 1) 1
  bulk := 1
  bulk_eq _ _ := rfl
  after_eq _ := rfl
  carrier := Fin 1 → ℚ
  act _ := (Matrix.toLin' : Matrix (Fin 1) (Fin 1) ℚ ≃ₗ[ℚ] _).toLinearMap
  act_one _ := Matrix.toLin'_one
  act_mul _ a b := Matrix.toLin'_mul a b
  act_comm _ _ _ a b := by
    have h (a b : Matrix (Fin 1) (Fin 1) ℚ) : a * b = b * a := by
      ext i j
      simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
    exact (Matrix.toLin'_mul a b).symm.trans ((congrArg _ (h a b)).trans (Matrix.toLin'_mul b a))
  rotate r _ := DistribMulAction.toLinearEquiv ℚ _ ((-1 : ℤˣ) ^ r)
  rotate_eq_refl r _ h := by
    have h : Even r := by
      by_contra h'
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h'
      rw [pow_succ, pow_mul, show finRotate 2 ^ 2 = 1 by decide, one_pow, one_mul] at h
      exact absurd h (by decide)
    ext v
    simp [h.neg_one_pow]
  rotate_add r s _ _ _ := by
    ext v
    simp [pow_add, mul_smul, smul_comm ((-1 : ℤˣ) ^ r)]
  rotate_act r _ i a b h v := by
    obtain rfl := eq_of_heq h
    exact ((Matrix.toLin' (show Matrix (Fin 1) (Fin 1) ℚ from a)).map_smul_of_tower
      ((-1 : ℤˣ) ^ r) v).symm

end FurtherTheory.EulerExamples
