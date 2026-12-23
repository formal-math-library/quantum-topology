/-
Hitchin's tensor written with a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# Hitchin's tensor in a Hamiltonian frame

Hitchin's tensor of a tangent vector of Teichmüller space is the combination of the products of the
Hamiltonian fields of a frame with the coefficients of the second order part of Hitchin's operator.

## Main results

* `FurtherNotions.HitchinOperator.isBivectorDecomposition_frame`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N q : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}

/-- The contraction of the coefficients of Hitchin's operator with the Hamiltonian fields. -/
theorem sum_hitchinCoeff_mul (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    {J' : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ)
    (i : Fin q) :
    ∑ j, hitchinCoeff (curvatureMap Q) Y (fun m => Q.complexStructure h hh m) J' i j m *
      L (X j m) = 2⁻¹ * (L (J' m (Y i m)) -
        Complex.I * L (Q.complexStructure h hh m (J' m (Y i m)))) := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ v, ∑ j, (curvatureMap Q m v (Y j m) : ℂ) * L (X j m) = L v := fun v => by
    conv_rhs => rw [← hF.sum_form_smul (eq_zero_of_curvatureMap Q m) v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h2 : ∀ v w, curvatureMap Q m v (Q.complexStructure h hh m w) =
      -curvatureMap Q m (Q.complexStructure h hh m v) w := fun v w => by
    have h3 : Q.complexStructure h hh m (Q.complexStructure h hh m w) = -w :=
      (Q.complexStructureData h hh m).2.1 w
    have h4 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
    rw [h4, ← form_complexStructure Q h hh, h3, ← h4, map_neg]
  rw [← h1 (J' m (Y i m)), ← h1 (Q.complexStructure h hh m (J' m (Y i m))), Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hitchinCoeff, hitchinTensor, h2]
  push_cast
  ring

variable (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
  Differentiable ℝ fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)

include hD

/-- The coefficients of Hitchin's operator are symmetric. -/
theorem hitchinCoeff_comm (y : EuclideanSpace ℝ (Fin N)) (a : Fin N) (i j : Fin q)
    (m : irreducibleModuli g n d) : letI := Q.charted
    hitchinCoeff (curvatureMap Q) Y
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y a) i j m =
    hitchinCoeff (curvatureMap Q) Y
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y a) j i m := by
  have h1 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  simp only [hitchinCoeff, hitchinTensor, h1]
  rw [form_coordVariation_comm hD y a m (Y i m) (Y j m),
    form_coordVariation_complexStructure_comm hD y a m (Y i m) (Y j m)]

/-- **Hitchin's tensor** is the combination of the products of the Hamiltonian fields with the
coefficients of Hitchin's operator. -/
theorem isBivectorDecomposition_frame (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    (y : EuclideanSpace ℝ (Fin N)) (v : Fin N → ℝ) (m : irreducibleModuli g n d)
    {G : LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : IsContractedBivector (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (fun X => ∑ a, v a • coordVariation Q C y a m X) (Q.formCovector m) G) :
    letI := Q.charted
    IsBivectorDecomposition G (Q.formCovector m) (Q.form m)
      (fun i j => ∑ a, (2 * Real.pi * v a : ℂ) * hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y a) i j m) fun i => X i m := by
  let := Q.charted
  let := Q.isManifold
  intro α Z
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) m
  have h1 : ∀ a, ∑ i, ∑ j, hitchinCoeff (curvatureMap Q) Y
      (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y a) i j m * α (X i m) * (2 * Real.pi * Q.form m (X j m) Z : ℝ) =
        2⁻¹ * (α (coordVariation Q C y a m Z) -
          Complex.I * α (J (coordVariation Q C y a m Z))) := fun a => by
    have h2 : ∀ j, (2 * Real.pi * Q.form m (X j m) Z : ℝ) =
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) m Z := fun j => hF.form_hamiltonian j m Z
    have h3 := isLinearMap_coordVariation hD y a m
    let K := h3.mk' _
    have h4 : coordVariation Q C y a m Z =
        ∑ j, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) m Z • coordVariation Q C y a m (Y j m) := by
      have h5 := congrArg K (hF.sum_smul_dual m Z)
      simp only [map_sum, map_smul] at h5
      exact h5.symm
    rw [Finset.sum_comm, h4]
    simp only [map_sum, map_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h6 := sum_hitchinCoeff_mul hF (J' := coordVariation Q C y a)
      (C.isTeichmullerPoint_lift y) m α.toLinearMap j
    simp only [h2, ← Finset.sum_mul, hitchinCoeff_comm hD y a _ j]
    rw [← hJ] at h6
    refine (congrArg (· * _) h6).trans ?_
    simp only [Complex.real_smul, ContinuousLinearMap.coe_coe]
    ring
  rw [hG.contract, ← hJ]
  simp only [map_sum, map_smul, Complex.real_smul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).symm
  refine Eq.trans ?_ ((congrArg ((v a : ℂ) * ·) (h1 a)).symm.trans ?_)
  · ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

end FurtherNotions.HitchinOperator

end
