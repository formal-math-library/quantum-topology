/-
Rotations of three-space by quaternions, and the phase of a quaternion at a direction.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.EndThree
import Mathlib.Analysis.Quaternion

/-!
# Rotations by quaternions and their phases

A unit quaternion `q` turns the vectors of three-space by conjugation. For a unit vector `m` the
complex number `phase q m` vanishes exactly when `m` is the opposite of the image of the first
coordinate vector, or of this vector itself. Its argument says how far `q` turns a frame about the
direction `m`: if `N` is the normal of a surface in the coordinates of a frame, the arguments at
`N` and at `-N` are half the sum and half the difference of the turn of the normal in the plane of
the last two vectors of the frame and of the turn of the projection of the first one.

## Main definitions

* `FurtherProofs.KuperbergFramed.imag`: a vector as an imaginary quaternion.
* `FurtherProofs.KuperbergFramed.rotor`: conjugation by a quaternion.
* `FurtherProofs.KuperbergFramed.phase`: the phase.

## Main results

* `FurtherProofs.KuperbergFramed.phase_mul_conj`, `FurtherProofs.KuperbergFramed.phase_mul`:
  the product of the phases at opposite directions.
* `FurtherProofs.KuperbergFramed.phase_rotor_mul`: the phase of a product.
* `FurtherProofs.KuperbergFramed.inner_rotor`, `FurtherProofs.KuperbergFramed.det_rotor`:
  unit quaternions act by rotations.
-/

open Manifold3.KKT
open scoped Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A vector of three-space as an imaginary quaternion. -/
def imag (v : VecThree) : ℍ[ℝ] :=
  ⟨0, v 0, v 1, v 2⟩

@[simp] theorem re_imag (v : VecThree) : (imag v).re = 0 := rfl

@[simp] theorem imI_imag (v : VecThree) : (imag v).imI = v 0 := rfl

@[simp] theorem imJ_imag (v : VecThree) : (imag v).imJ = v 1 := rfl

@[simp] theorem imK_imag (v : VecThree) : (imag v).imK = v 2 := rfl

/-- Conjugation by a quaternion, `v ↦ q v q̄`, on three-space. -/
def rotor (q : ℍ[ℝ]) : EndThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[(q * imag v * star q).imI, (q * imag v * star q).imJ,
        (q * imag v * star q).imK]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

theorem rotor_apply (q : ℍ[ℝ]) (v : VecThree) :
    rotor q v = !₂[(q * imag v * star q).imI, (q * imag v * star q).imJ,
      (q * imag v * star q).imK] := rfl

theorem imag_rotor (q : ℍ[ℝ]) (v : VecThree) : imag (rotor q v) = q * imag v * star q := by
  ext
  · simp
    ring
  all_goals simp [rotor_apply]

theorem imag_injective : Function.Injective imag := fun u v h => by
  ext i
  fin_cases i
  exacts [congrArg (·.imI) h, congrArg (·.imJ) h, congrArg (·.imK) h]

/-- A product acts by the composite. -/
theorem rotor_mul (p q : ℍ[ℝ]) : rotor (p * q) = rotor p * rotor q :=
  ContinuousLinearMap.ext fun v => imag_injective <| by
    show _ = imag (rotor p (rotor q v))
    rw [imag_rotor, imag_rotor, imag_rotor, star_mul]
    simp only [mul_assoc]

theorem rotor_one : rotor 1 = 1 :=
  ContinuousLinearMap.ext fun v => imag_injective <| by simp [imag_rotor]

/-- Conjugation by a unit quaternion keeps scalar products. -/
theorem inner_rotor (q : ℍ[ℝ]) (u v : VecThree) :
    inner ℝ (rotor q u) (rotor q v) = Quaternion.normSq q ^ 2 * inner ℝ u v := by
  simp [rotor_apply, PiLp.inner_apply, Fin.sum_univ_three, Quaternion.normSq_def']
  ring

/-- Conjugation by a quaternion keeps the orientation. -/
theorem det_rotor (q : ℍ[ℝ]) : (rotor q).det = Quaternion.normSq q ^ 3 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, rotor_apply, Quaternion.normSq_def']
  ring

theorem continuous_rotor : Continuous rotor := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [rotor_apply]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : Continuous fun q : ℍ[ℝ] => q * imag v * star q := by fun_prop
  fin_cases i
  exacts [Quaternion.continuous_imI.comp h, Quaternion.continuous_imJ.comp h,
    Quaternion.continuous_imK.comp h]

/-- The phase of the quaternion `q` at the direction `m`. -/
def phase (q : ℍ[ℝ]) (m : VecThree) : ℂ :=
  (1 + m 0) * ⟨q.re, q.imI⟩ + ⟨m 1, m 2⟩ * ⟨q.imK, q.imJ⟩

variable {p q : ℍ[ℝ]} {m : VecThree}

/-- The length of the phase. -/
theorem normSq_phase (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) :
    Complex.normSq (phase q m) =
      (1 + m 0) * (Quaternion.normSq q + inner ℝ m (rotor q (EuclideanSpace.single 0 1))) := by
  simp [phase, Complex.normSq_apply, Quaternion.normSq_def', rotor_apply, PiLp.inner_apply,
    Fin.sum_univ_three]
  linear_combination (q.imJ ^ 2 + q.imK ^ 2) * hm

/-- The product of the phase at a direction and the conjugate of the phase at its opposite turns
the projection of the first vector of the old frame to that of the new one. -/
theorem phase_mul_conj (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) :
    phase q m * conj (phase q (-m)) =
      ⟨rotor q (EuclideanSpace.single 0 1) 0 -
          m 0 * inner ℝ m (rotor q (EuclideanSpace.single 0 1)),
        m 2 * rotor q (EuclideanSpace.single 0 1) 1 -
          m 1 * rotor q (EuclideanSpace.single 0 1) 2⟩ := by
  apply Complex.ext
  · simp [phase, rotor_apply, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (-(q.imJ ^ 2 + q.imK ^ 2)) * hm
  · simp [phase, rotor_apply]
    ring

/-- The product of the phases at opposite directions turns the direction, seen in the plane of the
last two vectors, from the new frame to the old one. -/
theorem phase_mul (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) (q : ℍ[ℝ]) :
    phase q m * phase q (-m) =
      ⟨m 1, m 2⟩ * conj (⟨rotor (star q) m 1, rotor (star q) m 2⟩ : ℂ) := by
  apply Complex.ext
  · simp [phase, rotor_apply]
    linear_combination (q.imI ^ 2 - q.re ^ 2) * hm
  · simp [phase, rotor_apply]
    linear_combination (-2 * q.re * q.imI) * hm

theorem phase_eq (q : ℍ[ℝ]) (m : VecThree) :
    phase q m = ⟨q.re + (imag m * q).imI, q.imI - (imag m * q).re⟩ := by
  apply Complex.ext <;> simp [phase] <;> ring

/-- The phase of a product. -/
theorem phase_rotor_mul (hp : Quaternion.normSq p = 1) (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (q : ℍ[ℝ]) :
    phase p (rotor p m) * phase q m = (1 + m 0) * phase (p * q) (rotor p m) := by
  have h : imag (rotor p m) * p = p * imag m := by
    rw [imag_rotor, mul_assoc, Quaternion.star_mul_self, hp]
    simp
  rw [phase_eq p, phase_eq (p * q), ← mul_assoc, h]
  apply Complex.ext
  · simp [phase]
    linear_combination (-(p.imJ * q.imJ + p.imK * q.imK)) * hm
  · simp [phase]
    linear_combination (p.imJ * q.imK - p.imK * q.imJ) * hm

end FurtherProofs.KuperbergFramed

end
