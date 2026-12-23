import Canon.Lemmas.LieSuper.RotationTheta
import Mathlib.LinearAlgebra.Trace

/-!
# The theta graph of the rotation algebra with its Killing form

The Killing form `Tr(ad x ∘ ad y)` of the rotation algebra, `ℚ³` with the cross product, is minus
twice the dot product. It metrizes the rotation algebra, and the tensor of the theta graph for it
is `3`, the dimension of the algebra: the three edges carry the coefficient `-1 / 2` and the two
vertices twice the alternating tensor.
-/

namespace LieSuperalgebraB

namespace Witness

open Matrix Jacobi Jacobi.Diagram

/-- The Killing form `Tr(ad x ∘ ad y)` of the rotation algebra is minus twice the dot product. -/
theorem trace_mul_bracket_rotation :
    ((LinearMap.mul ℚ (Module.End ℚ (Fin 3 → ℚ))).compr₂ (LinearMap.trace ℚ (Fin 3 → ℚ))).compl₁₂
      rotation.bracket rotation.bracket = (-2 : ℚ) • dotForm := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rw [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
    LinearMap.smul_apply, LinearMap.smul_apply, dotForm_apply,
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 3)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Module.End.mul_apply, rotation_bracket, cross_apply, Fin.sum_univ_three, dotProduct,
    smul_eq_mul]
  simp
  ring

/-- The rotation algebra is metrized by its Killing form, minus twice the dot product. -/
theorem isMetrized_rotation_killing : rotation.IsMetrized ((-2 : ℚ) • dotForm) := by
  have h := isMetrized_rotation_dotForm
  have hc : (-2 : ℚ) ≠ 0 := by norm_num
  refine ⟨⟨fun x hx => h.nondegenerate.1 x fun y => ?_,
    fun y hy => h.nondegenerate.2 y fun x => ?_⟩,
    fun x hx y hy => ?_, fun i j x y hx hy => ?_, fun x y z => ?_⟩
  · have h1 := hx y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  · have h1 := hy x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  · have h1 := h.even x hx y hy
    simp [h1.1, h1.2]
  · have h1 := h.supersymmetric i j x y hx hy
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [h1]
    ring
  · have h1 := h.invariant x y z
    simp only [LinearMap.smul_apply]
    rw [h1]

/-- The Casimir coefficients of the Killing form in the standard basis of the rotation algebra:
`-1 / 2` times the identity matrix. -/
theorem casimirMatrix_killing_rotationBasis (i j : Fin 3) :
    casimirMatrix ((-2 : ℚ) • dotForm) rotationBasis.basis i j = if i = j then -1 / 2 else 0 := by
  have h : LinearMap.BilinForm.toMatrix rotationBasis.basis ((-2 : ℚ) • dotForm) =
      (-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, rotationBasis_basis, LinearMap.smul_apply,
      LinearMap.smul_apply, dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      single_dotProduct, one_mul, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply]
  have hinv : ((-1 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) *
      ((-2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  unfold casimirMatrix
  rw [h, Matrix.inv_eq_left_inv hinv, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Twice the alternating tensor has the state sum `-24` on the theta graph. -/
theorem stateSum_two_mul_epsilonInt_theta (c : Empty → Fin 3) :
    theta.stateSum (fun i j k => 2 * epsilonInt i j k) c = -24 := by
  rw [stateSum_eq_sum_comp (fun i j k => 2 * epsilonInt i j k) theta c thetaEdge (by decide)
    (by decide)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
  decide

/-- For the rotation algebra with its Killing form, the tensor of the theta graph is `3`: a
factor `-1 / 2` for each of the three edges, and twice the alternating tensor at the two
vertices. -/
theorem tensorCoeff_killing_theta (a : Fin 0 → Fin 3) :
    rotation.tensorCoeff ((-2 : ℚ) • dotForm) rotationBasis
      (theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))) a = 3 := by
  have h1 : rotationBasis.degree = fun _ => 0 := funext rotationBasis_degree
  have h2 : casimirMatrix ((-2 : ℚ) • dotForm) rotationBasis.basis =
      fun i j => if i = j then (-1 / 2 : ℚ) else 0 := by
    funext i j
    exact casimirMatrix_killing_rotationBasis i j
  have h3 : (fun i j k => -((-2 : ℚ) • dotForm) (rotation.bracket (rotationBasis.basis i)
      (rotationBasis.basis j)) (rotationBasis.basis k)) =
      fun i j k => Int.castRingHom ℚ (2 * epsilonInt i j k) := by
    funext i j k
    rw [rotationBasis_basis, LinearMap.smul_apply, LinearMap.smul_apply, rotation_bracket,
      dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply, dotProduct_single,
      mul_one, cross_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsilonInt]
  have hcard : (Finset.univ.filter fun x : HalfEdge (Fin 2) (Fin 0) =>
      rank x < rank ((theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))).pair x)).card =
      3 := by decide
  unfold tensorCoeff
  rw [h1, h2, h3, superStateSum_zero_diag,
    stateSum_ringHom (Int.castRingHom ℚ) (fun i j k => 2 * epsilonInt i j k),
    stateSum_relabelLegs, stateSum_two_mul_epsilonInt_theta, hcard]
  norm_num

end Witness

end LieSuperalgebraB
