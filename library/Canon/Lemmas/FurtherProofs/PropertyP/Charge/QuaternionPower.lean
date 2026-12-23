/-
The powers of quaternions preserve the orientation.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# The derivatives of the powers of quaternions

A quaternion commutes with an imaginary unit, and so does the derivative of a power at it.  So the
derivative is complex linear for a complex structure on the quaternions, and its determinant is not
negative.

## Main results

* `FurtherProofs.PropertyP.det_nonneg_of_commute`: maps which commute with a complex structure.
* `FurtherProofs.PropertyP.det_fderiv_pow_nonneg`: the powers of quaternions.
* `FurtherProofs.PropertyP.det_fderiv_pow_coe_pos`: the powers at real numbers.
-/

open scoped Quaternion
open Finset

noncomputable section

namespace FurtherProofs.PropertyP

/-- Linear maps which commute with a complex structure have non-negative determinants. -/
theorem det_nonneg_of_commute {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {J T : Module.End ℝ V} (hJ : J * J = -1) (hT : Commute T J) : 0 ≤ LinearMap.det T := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, hJ⟩
  let : Module ℂ V := Module.compHom V φ.toRingHom
  have hs : ∀ (z : ℂ) (v : V), z • v = φ z v := fun z v => rfl
  have : IsScalarTower ℝ ℂ V := ⟨fun r z v => by rw [hs, hs, map_smul]; rfl⟩
  let T' : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := map_add T
      map_smul' := fun z v => by
        have h1 : φ z = algebraMap ℝ (Module.End ℝ V) z.re + z.im • J :=
          Complex.liftAux_apply J hJ z
        have h2 : T (J v) = J (T v) := DFunLike.congr_fun hT.eq v
        simp [hs, h1, h2] }
  rw [show T = T'.restrictScalars ℝ from rfl, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- Each quaternion commutes with an imaginary unit. -/
theorem exists_sq_eq_neg_one_commute (p : ℍ[ℝ]) : ∃ m : ℍ[ℝ], m * m = -1 ∧ Commute m p := by
  obtain ⟨m, hm0, hm, hmp⟩ : ∃ m : ℍ[ℝ], m ≠ 0 ∧ m.re = 0 ∧ Commute m p := by
    by_cases h : p.im = 0
    · obtain ⟨m, h1, h2⟩ : ∃ m : ℍ[ℝ], m.re = 0 ∧ m.imI = 1 := ⟨⟨0, 1, 0, 0⟩, rfl, rfl⟩
      refine ⟨m, fun h3 => by simp [h3] at h2, h1, ?_⟩
      rw [← Quaternion.re_add_im p, h, add_zero]
      exact (Quaternion.coe_commute _ _).symm
    · refine ⟨p.im, h, p.re_im, ?_⟩
      nth_rw 2 [← Quaternion.re_add_im p]
      exact (Quaternion.coe_commute _ _).symm.add_right (Commute.refl _)
  refine ⟨‖m‖⁻¹ • m, ?_, hmp.smul_left _⟩
  have h1 := norm_ne_zero_iff.2 hm0
  rw [smul_mul_smul_comm, ← sq, ← sq, Quaternion.sq_eq_neg_normSq.2 hm,
    Quaternion.normSq_eq_norm_mul_self, smul_neg, Quaternion.smul_coe, ← sq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 h1), Quaternion.coe_one]

/-- The derivative of a power. -/
theorem fderiv_pow_apply (n : ℕ) (p y : ℍ[ℝ]) :
    fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) p y = ∑ i ∈ range n, p ^ (n.pred - i) * y * p ^ i := by
  rw [(hasFDerivAt_pow' n).fderiv, _root_.sum_apply]
  rfl

/-- **The powers of quaternions preserve the orientation.** -/
theorem det_fderiv_pow_nonneg (n : ℕ) (p : ℍ[ℝ]) :
    0 ≤ (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) p).det := by
  obtain ⟨m, hm, hmp⟩ := exists_sq_eq_neg_one_commute p
  refine det_nonneg_of_commute (J := LinearMap.mulLeft ℝ m) (LinearMap.ext fun y => ?_)
    (LinearMap.ext fun y => ?_)
  · show m * (m * y) = -y
    rw [← mul_assoc, hm, neg_one_mul]
  · show fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) p (m * y) = m * fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) p y
    rw [fderiv_pow_apply, fderiv_pow_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← (hmp.pow_right _).eq, mul_assoc, mul_assoc, mul_assoc]

/-- The derivative of a power at a real number. -/
theorem det_fderiv_pow_coe_pos {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    0 < (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (a : ℍ[ℝ])).det := by
  have h1 : (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (a : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
      (n * a ^ (n - 1) : ℝ) • LinearMap.id := LinearMap.ext fun y => by
    have h2 : ∀ i ∈ range n, (a : ℍ[ℝ]) ^ (n.pred - i) * y * (a : ℍ[ℝ]) ^ i = a ^ (n - 1) • y :=
      fun i hi => by
        have h3 : i + (n.pred - i) = n - 1 := by
          have := mem_range.1 hi
          rw [Nat.pred_eq_sub_one]
          omega
        rw [← Quaternion.coe_pow, ← Quaternion.coe_pow, Quaternion.coe_mul_eq_smul,
          Quaternion.mul_coe_eq_smul, smul_smul, ← pow_add, h3]
    show fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) a y = (n * a ^ (n - 1) : ℝ) • y
    rw [fderiv_pow_apply, sum_congr rfl h2, sum_const, card_range, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [ContinuousLinearMap.det, h1, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Quaternion.finrank_eq_four]
  have : (n * a ^ (n - 1) : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ ha)
  positivity

end FurtherProofs.PropertyP
