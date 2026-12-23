/-
Unit quaternions over rotations of three-space, chosen by averages.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quaternion lifts of rotations

For a rotation `A` of three-space, written `q ↦ A q` on the quaternions, and any quaternion `D`
the average `D - ∑ A e D e` over the three imaginary units `e` satisfies `A q · X = X · q`.  For
one of `1, i, j, k` it is not zero, so a unit quaternion over a rotation can be chosen smoothly
near it, and it is unique up to sign.

* `GaugeAnalysis.HomologySphereFrame.rotQ_mul_average`: the average intertwines.
* `GaugeAnalysis.HomologySphereFrame.exists_average_ne_zero`: some average is not zero.
* `GaugeAnalysis.HomologySphereFrame.unitLift`: the normalised average.
* `GaugeAnalysis.HomologySphereFrame.eq_or_eq_neg_of_intertwines`: uniqueness up to sign.
-/

open Matrix Quaternion SeibergWitten
open scoped Quaternion ContDiff

noncomputable section

namespace GaugeAnalysis.HomologySphereFrame

/-- The three imaginary units. -/
def axis (l : Fin 3) : ℍ[ℝ] := imQ (Pi.single l 1)

/-- The average of a quaternion over a matrix. -/
def average (A : Matrix (Fin 3) (Fin 3) ℝ) (D : ℍ[ℝ]) : ℍ[ℝ] :=
  D - ∑ l, rotQ A (axis l) * D * axis l

/-- The average scaled to norm one. -/
def unitLift (A : Matrix (Fin 3) (Fin 3) ℝ) (D : ℍ[ℝ]) : ℍ[ℝ] :=
  ‖average A D‖⁻¹ • average A D

private theorem axis_re (l : Fin 3) : (axis l).re = 0 := imQ_re _
private theorem axis_imI (l : Fin 3) : (axis l).imI = if l = 0 then 1 else 0 := by
  simp [axis, imQ_imI, Pi.single_apply, eq_comm]
private theorem axis_imJ (l : Fin 3) : (axis l).imJ = if l = 1 then 1 else 0 := by
  simp [axis, imQ_imJ, Pi.single_apply, eq_comm]
private theorem axis_imK (l : Fin 3) : (axis l).imK = if l = 2 then 1 else 0 := by
  simp [axis, imQ_imK, Pi.single_apply, eq_comm]

/-- A quaternion in the units. -/
theorem eq_re_add_axis (q : ℍ[ℝ]) :
    q = q.re • 1 + q.imI • axis 0 + q.imJ • axis 1 + q.imK • axis 2 := by
  ext <;> simp [axis_re, axis_imI, axis_imJ, axis_imK]

variable {A : Matrix (Fin 3) (Fin 3) ℝ}

/-- The rotated quaternion one. -/
theorem rotQ_one_quaternion (A : Matrix (Fin 3) (Fin 3) ℝ) : rotQ A 1 = 1 := by
  refine ext_re_imVec rfl ?_
  rw [imVec_rotQ, show imVec (1 : ℍ[ℝ]) = 0 by ext i; fin_cases i <;> rfl, mulVec_zero]

/-- Two units in products. -/
private theorem axis_mul :
    axis 0 * axis 0 = -1 ∧ axis 1 * axis 1 = -1 ∧ axis 2 * axis 2 = -1 ∧
      axis 0 * axis 1 = axis 2 ∧ axis 1 * axis 2 = axis 0 ∧ axis 2 * axis 0 = axis 1 ∧
      axis 1 * axis 0 = -axis 2 ∧ axis 2 * axis 1 = -axis 0 ∧ axis 0 * axis 2 = -axis 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [axis_re, axis_imI, axis_imJ, axis_imK]

private theorem rotQ_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) : rotQ A (-q) = -rotQ A q := by
  simpa using rotQ_smul A (-1) q

/-- **The average intertwines the rotation with multiplication on the right.** -/
theorem rotQ_mul_average (hA : A * Aᵀ = 1) (hd : A.det = 1) (D q : ℍ[ℝ]) :
    rotQ A q * average A D = average A D * q := by
  obtain ⟨h00, h11, h22, h01, h12, h20, h10, h21, h02⟩ := axis_mul
  have hU : ∀ a b : Fin 3, rotQ A (axis a) * rotQ A (axis b) = rotQ A (axis a * axis b) :=
    fun a b => (rotQ_mul hA hd _ _).symm
  have key : ∀ l, rotQ A (axis l) * average A D = average A D * axis l := by
    intro l
    fin_cases l <;>
      simp only [average, Fin.sum_univ_three, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, hU,
        h00, h11, h22, h01, h12, h20, h10, h21, h02, rotQ_neg, rotQ_one_quaternion, neg_mul,
        one_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [mul_assoc, h00, h11, h22, h01, h12, h20, h10, h21, h02, mul_neg, mul_one] <;>
      abel
  conv_lhs => rw [eq_re_add_axis q]
  conv_rhs => rw [eq_re_add_axis q]
  simp only [rotQ_add, rotQ_smul, rotQ_one_quaternion, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, key]

/-- **Some average is not zero.** -/
theorem exists_average_ne_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : ∃ D, average A D ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrArg QuaternionAlgebra.re (h 1)
  have hi := congrArg QuaternionAlgebra.imI (h (axis 0))
  have hj := congrArg QuaternionAlgebra.imJ (h (axis 1))
  have hk := congrArg QuaternionAlgebra.imK (h (axis 2))
  have hr : ∀ q, (rotQ A q).re = q.re ∧ (rotQ A q).imI = (A *ᵥ imVec q) 0 ∧
      (rotQ A q).imJ = (A *ᵥ imVec q) 1 ∧ (rotQ A q).imK = (A *ᵥ imVec q) 2 :=
    fun q => ⟨rfl, rfl, rfl, rfl⟩
  simp [average, Fin.sum_univ_three, axis_re, axis_imI, axis_imJ, axis_imK, hr, imVec, mulVec,
    dotProduct] at h1 hi hj hk
  linarith

/-- The lift has norm one and intertwines. -/
theorem unitLift_spec (hA : A * Aᵀ = 1) (hd : A.det = 1) {D : ℍ[ℝ]} (hD : average A D ≠ 0) :
    ‖unitLift A D‖ = 1 ∧ ∀ q, rotQ A q * unitLift A D = unitLift A D * q :=
  ⟨by rw [unitLift, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hD)],
    fun q => by rw [unitLift, mul_smul_comm, rotQ_mul_average hA hd, smul_mul_assoc]⟩

/-- **Unit quaternions over one rotation agree up to sign.** -/
theorem eq_or_eq_neg_of_intertwines {X Y : ℍ[ℝ]} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hXq : ∀ q, rotQ A q * X = X * q) (hYq : ∀ q, rotQ A q * Y = Y * q) : X = Y ∨ X = -Y := by
  have hY0 : Y ≠ 0 := fun h => by simp [h] at hY
  have hc : ∀ q, q * (Y⁻¹ * X) = Y⁻¹ * X * q := fun q => by
    apply mul_left_cancel₀ hY0
    rw [← mul_assoc, ← hYq, mul_assoc, ← mul_assoc Y Y⁻¹, mul_inv_cancel₀ hY0, one_mul, hXq,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hY0, one_mul]
  set c := Y⁻¹ * X with hcdef
  have hi := hc (axis 0)
  have hj := hc (axis 1)
  have i2 := congrArg QuaternionAlgebra.imJ hi
  have i3 := congrArg QuaternionAlgebra.imK hi
  have j3 := congrArg QuaternionAlgebra.imK hj
  simp [axis_re, axis_imI, axis_imJ, axis_imK] at i2 i3 j3
  have hre : c = (c.re : ℍ[ℝ]) := by ext <;> simp <;> linarith
  have hn : |c.re| = 1 := by
    have h1 : ‖c‖ = 1 := by rw [hcdef, norm_mul, norm_inv, hX, hY, inv_one, one_mul]
    rw [hre, Quaternion.norm_coe] at h1
    exact h1
  have hXc : X = Y * c := by rw [hcdef, ← mul_assoc, mul_inv_cancel₀ hY0, one_mul]
  rcases (abs_eq zero_le_one).1 hn with h | h
  · left; rw [hXc, hre, h]; simp
  · right; rw [hXc, hre, h]; simp

/-- The average depends smoothly on the matrix. -/
theorem contDiff_average (D : ℍ[ℝ]) :
    ContDiff ℝ ∞ fun a : Fin 3 → Fin 3 → ℝ => average (Matrix.of a) D := by
  let L : Fin 3 → (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] := fun l =>
    { toFun := fun a => rotQ (Matrix.of a) (axis l)
      map_add' := fun a b => by
        refine ext_re_imVec ?_ ?_
        · simp [rotQ_re, axis_re]
        · rw [imVec_add, imVec_rotQ, imVec_rotQ, imVec_rotQ]
          exact add_mulVec _ _ _
      map_smul' := fun c a => by
        refine ext_re_imVec ?_ ?_
        · simp [rotQ_re, axis_re]
        · rw [imVec_rotQ, RingHom.id_apply, imVec_smul, imVec_rotQ]
          exact smul_mulVec c (Matrix.of a) _ }
  exact contDiff_const.sub (ContDiff.sum fun l _ =>
    (((L l).toContinuousLinearMap).contDiff.mul contDiff_const).mul contDiff_const)

/-- The lift depends smoothly on the matrix where the average is not zero. -/
theorem contDiffAt_unitLift {D : ℍ[ℝ]} {a : Fin 3 → Fin 3 → ℝ}
    (h : average (Matrix.of a) D ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : Fin 3 → Fin 3 → ℝ => unitLift (Matrix.of a) D) a :=
  (((contDiff_average D).contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul
    (contDiff_average D).contDiffAt

end GaugeAnalysis.HomologySphereFrame

end
