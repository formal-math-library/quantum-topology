/-
A connection on the line whose holonomy depends on the order of the factors.
-/
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Manifold.ConnectionHolonomy
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# A nilpotent connection on the line

The connection `(E₁₂ + t E₂₃) dt` on the real line with values in `3 × 3` matrices.  The solution
of `k' = k A` on `[0, 1]` has the corner entry `t³ / 3`, that of `k' = A k` the entry `t³ / 6`, so
the connection tells the two orders of the factors apart.
-/

namespace Gauge.HolonomyNilpotent

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

/-- The matrix unit `E₁₂`. -/
def e₁₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1

/-- The matrix unit `E₂₃`. -/
def e₂₃ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1

/-- The matrix unit `E₁₃`. -/
def e₁₃ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 2 1

/-- The coefficient `E₁₂ + t E₂₃`. -/
def coeff (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := e₁₂ + t • e₂₃

/-- The connection `(E₁₂ + t E₂₃) dt`. -/
def connection : Connection 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid (Matrix (Fin 3) (Fin 3) ℂ)) :=
  Connection.ofContDiff
    (fun x => ContinuousLinearMap.smulRightL ℝ ℝ (Matrix (Fin 3) (Fin 3) ℂ)
      (ContinuousLinearMap.id ℝ ℝ) (coeff x))
    ((ContinuousLinearMap.smulRightL ℝ ℝ (Matrix (Fin 3) (Fin 3) ℂ)
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))
    fun _ _ => mem_lieAlgebra_top _

/-- On the velocity of the path `t ↦ t` the connection has the value `coeff t`. -/
theorem connection_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    connection (id t) ![mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (Icc 0 1) t (1 : ℝ)] = coeff t := by
  rw [Manifold.mfderivWithin_Icc_one zero_lt_one ht (hasDerivAt_id t).hasDerivWithinAt]
  refine (Connection.ofContDiff_apply _ _ _ _ _).trans ?_
  simp

/-- The coefficient is bounded on `[0, 1]`. -/
theorem norm_coeff_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖coeff t‖ ≤ ‖e₁₂‖ + ‖e₂₃‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The map `1 + t E₁₂ + (t² / 2) E₂₃ + c t³ E₁₃`. -/
def path (c : ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + t • e₁₂ + (t ^ 2 / 2) • e₂₃ + (c * t ^ 3) • e₁₃

/-- Its derivative. -/
theorem hasDerivAt_path (c t : ℝ) :
    HasDerivAt (path c) (coeff t + (3 * c * t ^ 2) • e₁₃) t := by
  refine (((((hasDerivAt_id t).smul_const e₁₂).const_add 1).add
    ((((hasDerivAt_pow 2 t).div_const 2)).smul_const e₂₃)).add
      (((hasDerivAt_pow 3 t).const_mul c).smul_const e₁₃)).congr_deriv ?_
  rw [one_smul, coeff]
  congr 2
  · norm_num
  · norm_num
    ring

/-- With `c = 1 / 3` it solves `k' = k A`. -/
theorem hasDerivAt_path_right (t : ℝ) :
    HasDerivAt (path (1 / 3)) (path (1 / 3) t * coeff t) t := by
  refine (hasDerivAt_path _ t).congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [path, coeff, e₁₂, e₂₃, e₁₃, Matrix.mul_apply, Matrix.single] <;>
    ring

/-- With `c = 1 / 6` it solves `k' = A k`. -/
theorem hasDerivAt_path_left (t : ℝ) :
    HasDerivAt (path (1 / 6)) (coeff t * path (1 / 6) t) t := by
  refine (hasDerivAt_path _ t).congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [path, coeff, e₁₂, e₂₃, e₁₃, Matrix.mul_apply, Matrix.single] <;>
    ring

/-- The two ends differ in the corner. -/
theorem path_one_ne : path (1 / 6) 1 ≠ path (1 / 3) 1 := fun h => by
  have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X 0 2) h
  norm_num [path, e₁₂, e₂₃, e₁₃, Matrix.single] at this

end

end Gauge.HolonomyNilpotent
