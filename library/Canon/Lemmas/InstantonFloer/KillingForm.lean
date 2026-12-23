/-
The Killing form of the quaternions with the commutator as bracket, and elementary integrals over
the 3-sphere of unit quaternions.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Killing form of the quaternions and integrals over the 3-sphere

* `SingularInstanton.killingForm_quaternion`: the Killing form of the quaternions with the
  commutator is minus eight times the product of the imaginary parts.
* `SingularInstanton.sphereIntegral_const_eq`: the integral of a constant over the 3-sphere.
-/

open scoped Quaternion
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

attribute [local instance] LieRing.ofAssociativeRing

/-- The Killing form of the quaternions is minus eight times the product of the imaginary
parts. -/
theorem killingForm_quaternion (p q : ℍ[ℝ]) :
    killingForm ℝ ℍ[ℝ] p q = -8 * (p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) := by
  let B : Module.Basis (Fin 4) ℝ ℍ[ℝ] := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
  have hr : ∀ (z : ℍ[ℝ]) (i : Fin 4), B.repr z i = ![z.re, z.imI, z.imJ, z.imK] i :=
    fun _ _ => rfl
  have e : ∀ i, (B i).re = ![1, 0, 0, 0] i ∧ (B i).imI = ![0, 1, 0, 0] i ∧
      (B i).imJ = ![0, 0, 1, 0] i ∧ (B i).imK = ![0, 0, 0, 1] i := by
    intro i
    have h : ∀ j, ![(B i).re, (B i).imI, (B i).imJ, (B i).imK] j = if i = j then 1 else 0 :=
      fun j => by rw [← hr, B.repr_self, Finsupp.single_apply]
    fin_cases i <;> exact ⟨h 0, h 1, h 2, h 3⟩
  have key : ∀ f : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ],
      (∀ z, f z = p * (q * z - z * q) - (q * z - z * q) * p) →
      LinearMap.trace ℝ ℍ[ℝ] f = -8 * (p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) := by
    intro f hf
    rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fin.sum_univ_four]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, hr, hf]
    simp [e, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
    ring
  rw [killingForm_apply_apply]
  exact key _ fun _ => rfl

/-- The 3-sphere has volume `2 π²`. -/
theorem sphereIntegral_const_eq (c : ℝ) :
    sphereIntegral (fun _ => c) = 2 * Real.pi ^ 2 * c := by
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [sphereIntegral, integral_const, Measure.real, Measure.toSphere_apply_univ,
    EuclideanSpace.volume_ball]
  norm_num [hG]
  refine Or.inl ?_
  rw [ENNReal.toReal_ofReal (by positivity), show Real.sqrt Real.pi ^ 4 =
    (Real.sqrt Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
  ring

/-- The integral is homogeneous. -/
theorem sphereIntegral_const_mul (c : ℝ) (F : ℍ[ℝ] → ℝ) :
    sphereIntegral (fun x => c * F x) = c * sphereIntegral F :=
  integral_const_mul c _

end SingularInstanton
