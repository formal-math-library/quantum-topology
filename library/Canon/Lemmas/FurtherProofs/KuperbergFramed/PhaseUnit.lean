/-
Unit quaternions with a prescribed phase at one direction.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Screw

/-!
# Quaternions with a prescribed phase at a direction

A unit quaternion turns the first coordinate vector. The screw about a direction `u` multiplies its
phase at `u` by a number of the circle and keeps the phase at `-u`. Here the number may be any
complex number of the unit disc. Then the first coordinate vector is turned away from `u`, and only
if this vector is `u` the quaternion is not defined.

## Main definitions

* `phaseUnit c u`: the unit quaternion.

## Main results

* `phaseUnit_exp`: for a number of the circle it is the screw.
* `inner_rotor_phaseUnit_le`: it turns the first coordinate vector away from `u`.
* `phaseUnit_conj_neg`: the quaternion for the opposite direction.
-/

open Manifold Manifold3.KKT TranslationFilling
open scoped Quaternion Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The part of `1` seen at the direction `u`, multiplied by `c`, and the other part of `1`. -/
def phaseQuat (c : ℂ) (u : VecThree) : ℍ[ℝ] := seen 1 u * (c : ℍ[ℝ]) + seen 1 (-u)

variable {c : ℂ} {u : VecThree}

/-- For `1` nothing changes. -/
theorem phaseQuat_one (u : VecThree) : phaseQuat 1 u = 1 := by
  rw [phaseQuat, Quaternion.coeComplex_one, mul_one, seen_add_seen_neg]

/-- Its length. -/
theorem normSq_phaseQuat (hu : ‖u‖ = 1) (c : ℂ) : Quaternion.normSq (phaseQuat c u) =
    ((1 + u 0) * Complex.normSq c + (1 - u 0)) / 2 := by
  have h := norm_sq_three u
  rw [hu] at h
  simp [phaseQuat, seen, Quaternion.normSq_def', Complex.normSq_apply]
  linear_combination -((c.re - 1) ^ 2 + c.im ^ 2) / 4 * h

/-- For a number of the circle it is the screw. -/
theorem phaseQuat_exp (a : ℝ) (u : VecThree) :
    phaseQuat (Complex.exp (2 * a * Complex.I)) u = screw a u := by
  have hc : Complex.exp (2 * a * Complex.I) = ⟨Real.cos a ^ 2 - Real.sin a ^ 2,
      2 * Real.sin a * Real.cos a⟩ := by
    have e : (2 * a * Complex.I : ℂ) = ((2 * a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    apply Complex.ext
    · rw [e, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul']
    · rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq a
  rw [hc]
  ext
  · simp [phaseQuat, seen, screw]
    linear_combination (u 0 - 1) / 2 * h1
  · simp [phaseQuat, seen, screw]
    ring
  · simp [phaseQuat, seen, screw]
    linear_combination -(u 2 / 2) * h1
  · simp [phaseQuat, seen, screw]
    linear_combination (u 1 / 2) * h1

/-- The phase at the opposite direction. -/
theorem phase_phaseQuat_neg (hu : ‖u‖ = 1) (c : ℂ) :
    phase (phaseQuat c u) (-u) = (1 - u 0 : ℝ) := by
  have h := norm_sq_three u
  rw [hu, one_pow] at h
  have h' : (-u) 0 ^ 2 + (-u) 1 ^ 2 + (-u) 2 ^ 2 = 1 := by simpa using h.symm
  rw [phaseQuat, phase_add, phase_mul_coe, phase_seen_neg h.symm, zero_mul, zero_add, phase_seen h',
    phase_one]
  simp [sub_eq_add_neg]

/-- The quaternion does not vanish. -/
theorem normSq_phaseQuat_pos (hu : ‖u‖ = 1) (h1 : u 0 < 1) (c : ℂ) :
    0 < Quaternion.normSq (phaseQuat c u) := by
  rw [normSq_phaseQuat hu]
  have h := norm_sq_three u
  rw [hu, one_pow] at h
  have h2 : 0 ≤ 1 + u 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have := mul_nonneg h2 (Complex.normSq_nonneg c)
  linarith

/-- The unit quaternion of the same direction. -/
def phaseUnit (c : ℂ) (u : VecThree) : ℍ[ℝ] := ‖phaseQuat c u‖⁻¹ • phaseQuat c u

/-- For `1` nothing is turned. -/
theorem phaseUnit_one (u : VecThree) : phaseUnit 1 u = 1 := by
  rw [phaseUnit, phaseQuat_one, norm_one, inv_one, one_smul]

/-- It is a unit quaternion. -/
theorem normSq_phaseUnit (hu : ‖u‖ = 1) (h1 : u 0 < 1) (c : ℂ) :
    Quaternion.normSq (phaseUnit c u) = 1 := by
  have h2 := normSq_phaseQuat_pos hu h1 c
  rw [phaseUnit, Quaternion.normSq_smul, inv_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
    inv_mul_cancel₀ h2.ne']

/-- **The first vector of the turned frame** is not nearer to the direction. -/
theorem inner_rotor_phaseUnit_le (hu : ‖u‖ = 1) (h1 : u 0 < 1) (hc : ‖c‖ ≤ 1) :
    inner ℝ u (rotor (phaseUnit c u) (EuclideanSpace.single 0 1)) ≤ u 0 := by
  have h := norm_sq_three u
  rw [hu, one_pow] at h
  have h' : (-u) 0 ^ 2 + (-u) 1 ^ 2 + (-u) 2 ^ 2 = 1 := by simpa using h.symm
  have h2 := normSq_phase h' (phaseUnit c u)
  have h3 : Quaternion.normSq (phaseQuat c u) ≤ 1 := by
    rw [normSq_phaseQuat hu]
    have h4 : 0 ≤ 1 + u 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    have h5 : Complex.normSq c ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg c) hc
    nlinarith
  have h6 := normSq_phaseQuat_pos hu h1 c
  have h7 : 1 ≤ ‖phaseQuat c u‖⁻¹ * ‖phaseQuat c u‖⁻¹ := by
    rw [← mul_inv, ← Quaternion.normSq_eq_norm_mul_self]
    exact (one_le_inv₀ h6).2 h3
  rw [normSq_phaseUnit hu h1, phaseUnit, phase_smul, phase_phaseQuat_neg hu, ← Complex.ofReal_mul,
    Complex.normSq_ofReal, inner_neg_left, PiLp.neg_apply] at h2
  rw [phaseUnit]
  have h8 : 0 < 1 - u 0 := by linarith
  have h9 := mul_left_cancel₀ h8.ne' (a := 1 - u 0) (Eq.trans (by ring) (h2.trans (by ring)) :
    (1 - u 0) * (‖phaseQuat c u‖⁻¹ * ‖phaseQuat c u‖⁻¹ * (1 - u 0)) = (1 - u 0) * (1 - inner ℝ u
      (rotor (‖phaseQuat c u‖⁻¹ • phaseQuat c u) (EuclideanSpace.single 0 1))))
  linarith [mul_le_mul_of_nonneg_right h7 h8.le]

/-- **The screw.** -/
theorem phaseUnit_exp (hu : ‖u‖ = 1) (a : ℝ) :
    phaseUnit (Complex.exp (2 * a * Complex.I)) u = screw a u := by
  have h1 := normSq_screw hu a
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  have h2 : ‖screw a u‖ = 1 := by nlinarith [norm_nonneg (screw a u)]
  rw [phaseUnit, phaseQuat_exp, h2, inv_one, one_smul]

/-- **The quaternion for the opposite direction.** -/
theorem phaseUnit_conj_neg (hc : ‖c‖ = 1) (u : VecThree) :
    phaseUnit (conj c) (-u) * (c : ℍ[ℝ]) = phaseUnit c u := by
  have h1 : (conj c : ℂ) * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    simp
  have h2 : phaseQuat (conj c) (-u) * (c : ℍ[ℝ]) = phaseQuat c u := by
    rw [phaseQuat, phaseQuat, neg_neg, add_mul, mul_assoc, ← Quaternion.coeComplex_mul, h1,
      Quaternion.coeComplex_one, mul_one, add_comm]
  have h3 : ‖(c : ℍ[ℝ])‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← hc, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Quaternion.normSq_def']
    simp [sq]
  have h4 : ‖phaseQuat (conj c) (-u)‖ = ‖phaseQuat c u‖ := by
    rw [← h2, norm_mul, h3, mul_one]
  rw [phaseUnit, phaseUnit, h4, smul_mul_assoc, h2]

/-- The quaternion depends continuously on the number and the direction. -/
theorem continuousAt_phaseUnit {X : Type*} [TopologicalSpace X] {c : X → ℂ} {u : X → VecThree}
    {x : X} (hc : ContinuousAt c x) (hu : ContinuousAt u x) (hux : ‖u x‖ = 1) (h1 : u x 0 < 1) :
    ContinuousAt (fun y => phaseUnit (c y) (u y)) x := by
  have h2 : ContinuousAt (fun y => phaseQuat (c y) (u y)) x :=
    ((continuous_seen.continuousAt.comp (continuousAt_const.prodMk hu)).mul
      (continuous_coeComplex.continuousAt.comp hc)).add
        (continuous_seen.continuousAt.comp (continuousAt_const.prodMk hu.neg))
  refine (h2.norm.inv₀ fun h3 => ?_).smul h2
  have h4 := normSq_phaseQuat_pos hux h1 (c x)
  rw [Quaternion.normSq_eq_norm_mul_self, h3, mul_zero] at h4
  exact h4.false

end FurtherProofs.KuperbergFramed

end
