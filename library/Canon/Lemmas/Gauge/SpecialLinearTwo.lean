/-
The Lie algebra of `SL(2, ℂ)`: the complex `2 × 2` matrices of trace zero.
-/
import Canon.Lemmas.Gauge.SpecialLinear
import Mathlib.Topology.Instances.Matrix

/-!
# The Lie algebra of `SL(2, ℂ)`

The group `SL(2, ℂ)` is `MonoidHom.mker Matrix.detMonoidHom`, a submonoid of the complex
`2 × 2` matrices.

* `Gauge.det_exp_fin_two`: `det (exp X) = exp (trace X)` for a complex `2 × 2` matrix `X`.
* `Gauge.mem_lieAlgebra_mker_det_fin_two_iff`: a complex `2 × 2` matrix lies in the Lie algebra
  of `SL(2, ℂ)`, in the sense of `Gauge.lieAlgebra`, exactly when its trace is zero.
-/

open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Gauge

/-- The adjugate of a `2 × 2` matrix `X` is `trace X • 1 - X`. -/
theorem adjugate_fin_two_eq_trace_smul_one_sub (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X.adjugate = X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

/-- The adjugate of the exponential of a complex `2 × 2` matrix is the exponential of its
adjugate. -/
theorem adjugate_exp_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (NormedSpace.exp X).adjugate = NormedSpace.exp X.adjugate := by
  let f : Matrix (Fin 2) (Fin 2) ℂ →+* (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    { toFun := fun A => MulOpposite.op A.adjugate
      map_one' := by simp
      map_mul' := fun A B => by simp [Matrix.adjugate_mul_distrib]
      map_zero' := by simp
      map_add' := fun A B => by
        rw [← MulOpposite.op_add]
        congr 1
        rw [adjugate_fin_two_eq_trace_smul_one_sub, adjugate_fin_two_eq_trace_smul_one_sub,
          adjugate_fin_two_eq_trace_smul_one_sub, Matrix.trace_add, add_smul]
        abel }
  have hf : Continuous f := MulOpposite.continuous_op.comp continuous_id.matrix_adjugate
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) f hf X
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin 2) (Fin 2) ℂ)).symm ▸ edist_lt_top _ _)
  exact MulOpposite.op_injective (h.trans (NormedSpace.exp_op _))

/-- The determinant of the exponential of a complex `2 × 2` matrix is the exponential of its
trace. -/
theorem det_exp_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  have h1 : NormedSpace.exp X * (NormedSpace.exp X).adjugate =
      (NormedSpace.exp X).det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.mul_adjugate _
  have hc : Commute (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-X) :=
    ((Commute.one_left X).smul_left _).neg_right
  have h2 : NormedSpace.exp (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) X.trace
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    rw [← h, Complex.exp_eq_exp_ℂ]
  rw [adjugate_exp_fin_two, adjugate_fin_two_eq_trace_smul_one_sub, sub_eq_add_neg,
    Matrix.exp_add_of_commute _ _ hc, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
    NormedSpace.exp_zero] at h1
  have h3 := congrFun (congrFun h1 0) 0
  simpa using h3.symm

/-- The Lie algebra of `SL(2, ℂ)`: a complex `2 × 2` matrix `X` has `det (exp (t X)) = 1` for
every real `t` exactly when its trace is zero. -/
theorem mem_lieAlgebra_mker_det_fin_two_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) ↔
      X.trace = 0 := by
  constructor
  · intro hX
    by_contra hne
    have hpos : 0 < ‖X.trace‖ := norm_pos_iff.mpr hne
    have h1 := hX (1 / ‖X.trace‖)
    rw [MonoidHom.mem_mker] at h1
    change (NormedSpace.exp ((1 / ‖X.trace‖) • X)).det = 1 at h1
    rw [det_exp_fin_two, Matrix.trace_smul, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hnorm : ‖(1 / ‖X.trace‖) • X.trace‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
        inv_mul_cancel₀ hpos.ne']
    rw [hm] at hnorm
    have h2 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h2] at hnorm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hnorm
    · have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs hm0
      nlinarith [Real.two_le_pi]
  · intro hX t
    rw [MonoidHom.mem_mker]
    change (NormedSpace.exp (t • X)).det = 1
    rw [det_exp_fin_two, Matrix.trace_smul, hX, smul_zero, Complex.exp_zero]

end Gauge
