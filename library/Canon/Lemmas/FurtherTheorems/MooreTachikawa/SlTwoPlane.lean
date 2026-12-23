/-
Dilations and pairs of symplectic planes under `SL₂`.
-/
import Canon.Lemmas.Hamiltonian.SlTwoPlane
import Canon.Lemmas.Hamiltonian.WeightComodule
import Mathlib.Algebra.DualNumber

/-!
# Two symplectic planes under `SL₂`

Dilations of the plane commute with `SL₂` and scale its moment map with weight two.  On two planes
the determinant vanishes where the moment map does, but not to first order.

## Main results

* `FurtherTheorems.MooreTachikawa.twoPlaneDet_sq_mem`: on two planes the square of the determinant
  vanishes where the moment map does.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness
open GarsideBaxter.MooreTachikawa PoissonPlane
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- Dilations commute with linear maps. -/
theorem weightAct_slPlaneAct (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (x : Plane ℂ) :
    weightAct (planeWeight 1 1) t (slPlaneAct g x) =
      slPlaneAct g (weightAct (planeWeight 1 1) t x) := by
  refine DFunLike.congr_fun (f := (weightAct (planeWeight 1 1) t).comp (slPlaneAct g))
    (g := (slPlaneAct g).comp (weightAct (planeWeight 1 1) t))
    (MvPolynomial.algHom_ext fun i ↦ ?_) x
  fin_cases i <;> simp [slPlaneAct_X, weightAct_X, Fin.sum_univ_two, smul_comm (t _)]

/-- Dilations commute with `SL₂`. -/
theorem weightAct_slPlaneAction (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (g : (ComplexAlgebraicGroup.specialLinear 2).Point) (x : Plane ℂ) :
    weightAct (planeWeight 1 1) t (slPlaneAction.act g x) =
      slPlaneAction.act g (weightAct (planeWeight 1 1) t x) :=
  (congrArg _ (DFunLike.congr_fun (slPlaneAction_act g) x)).trans
    ((weightAct_slPlaneAct t g x).trans (DFunLike.congr_fun (slPlaneAction_act g) _).symm)

/-- The moment maps are quadratic. -/
theorem weightAct_slPlaneComoment (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    weightAct (planeWeight 1 1) t (slPlaneComoment ξ) = t (T 2) • slPlaneComoment ξ := by
  have h2 : t (T 2) = t (T 1) * t (T 1) := by rw [← map_mul, ← LaurentPolynomial.T_add]; rfl
  have hX : ∀ i : Fin 2, weightAct (planeWeight 1 1) t (X i) = t (T 1) • X i := fun i ↦ by
    rw [weightAct_X]
    fin_cases i <;> rfl
  simp only [slPlaneComoment_apply, quadraticForm_apply, h2, map_add, map_sub, map_smul, map_mul,
    hX, smul_mul_smul_comm, pow_two]
  module

/-- The determinant of two vectors. -/
def twoPlaneDet : Plane ℂ ⊗[ℂ] Plane ℂ :=
  X 0 ⊗ₜ X 1 - X 1 ⊗ₜ X 0

/-- The determinant is invariant. -/
theorem map_twoPlaneDet (g : (ComplexAlgebraicGroup.specialLinear 2).Point) :
    Algebra.TensorProduct.map (slPlaneAction.act g) (slPlaneAction.act g) twoPlaneDet =
      twoPlaneDet := by
  have hd := (Matrix.det_fin_two _).symm.trans (det_mapMatrix_generic g)
  have h : ∀ i, slPlaneAction.act g (X i) = _ := fun i ↦
    (DFunLike.congr_fun (slPlaneAction_act g) _).trans (slPlaneAct_X g i)
  generalize AlgHom.mapMatrix (m := Fin 2) g (SpecialLinearFunctions.generic ℂ 2) = A at hd h
  simp only [twoPlaneDet, map_sub, Algebra.TensorProduct.map_tmul, h, Fin.sum_univ_two,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_tmul,
    tmul_add, ← smul_tmul', tmul_smul]
  linear_combination (norm := module) hd • (X 0 ⊗ₜ[ℂ] X 1 - X 1 ⊗ₜ[ℂ] X 0 : Plane ℂ ⊗[ℂ] Plane ℂ)

/-- The ideal of the moment map of `SL₂` on two planes. -/
abbrev twoPlaneIdeal : Ideal (Plane ℂ ⊗[ℂ] Plane ℂ) :=
  Ideal.span (Set.range fun η : (ComplexAlgebraicGroup.specialLinear 2).LieAlg ↦
    slPlaneAction.comoment η ⊗ₜ[ℂ] (1 : Plane ℂ) + (1 : Plane ℂ) ⊗ₜ slPlaneAction.comoment η)

/-- The square of the determinant vanishes where the moment map does. -/
theorem twoPlaneDet_sq_mem : twoPlaneDet ^ 2 ∈ twoPlaneIdeal := by
  have hm : ∀ (η : SlTwo.Lie) (p : Plane ℂ), (2 : ℂ)⁻¹ • quadraticForm (SlTwo.mat η) = p →
      p ⊗ₜ[ℂ] (1 : Plane ℂ) + (1 : Plane ℂ) ⊗ₜ p ∈ twoPlaneIdeal := by
    rintro η _ rfl
    exact Ideal.subset_span ⟨η, rfl⟩
  have he := hm ((2 : ℂ) • SlTwo.tangentE) (X 1 ^ 2) (by
    simp [SlTwo.mat_e, quadraticForm_apply])
  have hf := hm ((-2 : ℂ) • SlTwo.tangentF) (X 0 ^ 2) (by
    simp [SlTwo.mat_f, quadraticForm_apply])
  have hh := hm SlTwo.tangentH (X 0 * X 1) (by
    simp [SlTwo.mat_h, quadraticForm_apply, ← two_smul ℂ, smul_smul])
  let L : Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] Plane ℂ := Algebra.TensorProduct.includeLeft
  let R : Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] Plane ℂ := Algebra.TensorProduct.includeRight
  have hd : twoPlaneDet = L (X 0) * R (X 1) - L (X 1) * R (X 0) := by simp [twoPlaneDet, L, R]
  have h : twoPlaneDet ^ 2 = L (X 0) ^ 2 * (L (X 1 ^ 2) + R (X 1 ^ 2)) +
      L (X 1) ^ 2 * (L (X 0 ^ 2) + R (X 0 ^ 2)) -
        2 * L (X 0) * L (X 1) * (L (X 0 * X 1) + R (X 0 * X 1)) := by
    simp only [hd, map_pow, map_mul]
    ring
  exact h ▸ sub_mem (add_mem (Ideal.mul_mem_left _ _ he) (Ideal.mul_mem_left _ _ hf))
    (Ideal.mul_mem_left _ _ hh)

/-- The determinant does not vanish to first order there. -/
theorem twoPlaneDet_notMem : twoPlaneDet ∉ twoPlaneIdeal := by
  let θ : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] DualNumber ℂ ⊗[ℂ] DualNumber ℂ :=
    Algebra.TensorProduct.map (aeval ![DualNumber.eps, 0]) (aeval ![0, DualNumber.eps])
  intro h
  have hle : twoPlaneIdeal ≤ RingHom.ker θ := Ideal.span_le.2 (by
    rintro _ ⟨η, rfl⟩
    show θ (((2 : ℂ)⁻¹ • quadraticForm (SlTwo.mat η)) ⊗ₜ 1 +
      1 ⊗ₜ ((2 : ℂ)⁻¹ • quadraticForm (SlTwo.mat η))) = 0
    simp [θ, quadraticForm_apply, pow_two])
  have h0 : θ twoPlaneDet = 0 := hle h
  have h1 := congrArg (TensorProduct.lid ℂ ℂ)
    (congrArg (TensorProduct.map (TrivSqZeroExt.sndHom ℂ ℂ) (TrivSqZeroExt.sndHom ℂ ℂ)) h0)
  simp [θ, twoPlaneDet] at h1

end FurtherTheorems.MooreTachikawa
