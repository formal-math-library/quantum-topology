/-
Linear algebra of the Jacobian of a change of variables in three dimensions.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PartialDerivative

/-!
# The Jacobian in dimension three

A 2-form on `ℝ³` is given by the vector of its components `(12)`, `(20)`, `(01)`, and a pullback by
a linear map acts on this vector by the adjugate.  The rows of the adjugate of a Jacobian are
divergence free, which makes the divergence of densitised vector fields invariant.

## Main results

* `GaugeAnalysis.sum_pullback_pair`: the pullback of a 2-form through the adjugate.
* `GaugeAnalysis.mul_adjugate_pullback`, `GaugeAnalysis.inv_pullback_mul`: the Gram matrix of a pullback.
* `GaugeAnalysis.sum_pderiv_adjugate_jacobian`: the rows of the adjugate are divergence free.
-/

open Matrix InstantonWeb
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The components `(d + 1, d + 2)` of the pullback of an alternating array by the matrix `J` are
the adjugate of `J` applied to these components of the array. -/
theorem sum_pullback_pair (J : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → Fin 3 → V)
    (hβ : ∀ a b, β b a = -β a b) (hd : ∀ a, β a a = 0) (d : Fin 3) :
    ∑ a, ∑ b, (J a (d + 1) * J b (d + 2)) • β a b =
      ∑ a, J.adjugate d a • β (a + 1) (a + 2) := by
  have h10 := hβ 0 1
  have h02 := hβ 2 0
  have h21 := hβ 1 2
  fin_cases d <;>
    (simp [Fin.sum_univ_three, adjugate_fin_three, hd, h10, h02, h21]
     module)

/-- The adjugate removes the outer matrix of a pulled back bilinear form. -/
theorem mul_adjugate_pullback {n : Type*} [Fintype n] [DecidableEq n] (J G : Matrix n n ℝ) :
    Jᵀ * G * J * J.adjugate = J.det • (Jᵀ * G) := by
  rw [mul_assoc, mul_adjugate]
  simp

/-- The inverse of a pulled back Gram matrix, with the transpose removed by the adjugate. -/
theorem inv_pullback_mul {n : Type*} [Fintype n] [DecidableEq n] (J G : Matrix n n ℝ)
    (hJ : J.det ≠ 0) : J.det • ((Jᵀ * G * J)⁻¹ * Jᵀ) = J.adjugate * G⁻¹ := by
  have hJt : Jᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul _ (Ne.isUnit hJt), mul_one,
    inv_def, Ring.inverse_eq_inv, smul_mul, smul_smul, mul_inv_cancel₀ hJ, one_smul]

/-- The volume density of a pulled back Gram matrix. -/
theorem sqrt_det_pullback {n : Type*} [Fintype n] [DecidableEq n] (J G : Matrix n n ℝ)
    (hJ : 0 < J.det) : Real.sqrt (Jᵀ * G * J).det = J.det * Real.sqrt G.det := by
  rw [det_mul, det_mul, det_transpose,
    show J.det * G.det * J.det = J.det ^ 2 * G.det by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hJ.le]

/-- The rows of the adjugate of a Jacobian are divergence free: the identity of Piola. -/
theorem sum_pderiv_adjugate_jacobian {ψ : Coord 3 → Coord 3} {x : Coord 3}
    (h : ContDiffAt ℝ ∞ ψ x) (a : Fin 3) :
    ∑ μ, pderiv μ (fun y => (jacobian ψ y).adjugate μ a) x = 0 := by
  have hJ : ∀ i j, DifferentiableAt ℝ (fun y => jacobian ψ y i j) x := fun i j =>
    (contDiffAt_jacobian h i j).differentiableAt (by simp)
  have hm : ∀ (ν i j k l : Fin 3), pderiv ν (fun y => jacobian ψ y i j * jacobian ψ y k l) x =
      pderiv ν (fun y => jacobian ψ y i j) x * jacobian ψ x k l +
        jacobian ψ x i j * pderiv ν (fun y => jacobian ψ y k l) x := fun ν i j k l => by
    simpa [smul_eq_mul] using pderiv_smul (μ := ν) (hJ i j) (hJ k l)
  have hs : ∀ (ν : Fin 3) (f g : Coord 3 → ℝ), DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      pderiv ν (fun y => f y - g y) x = pderiv ν f x - pderiv ν g x := fun ν f g hf hg => by
    simp [pderiv, fderiv_fun_sub hf hg]
  have hn : ∀ (ν : Fin 3) (f g : Coord 3 → ℝ), DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      pderiv ν (fun y => -f y + g y) x = -pderiv ν f x + pderiv ν g x := fun ν f g hf hg => by
    simp [pderiv, fderiv_fun_add hf.fun_neg hg]
  have hc := pderiv_jacobian_comm h
  fin_cases a <;>
    (simp only [Fin.sum_univ_three, adjugate_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, 
      Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.vecHead]
     simp only [hs _ _ _ ((hJ _ _).fun_mul (hJ _ _)) ((hJ _ _).fun_mul (hJ _ _)),
      hn _ _ _ ((hJ _ _).fun_mul (hJ _ _)) ((hJ _ _).fun_mul (hJ _ _)), hm,
      hc _ 0 1, hc _ 0 2, hc _ 1 2]
     ring)

end GaugeAnalysis
