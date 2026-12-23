/-
Unit quaternions which turn the first imaginary unit into a given unit vector.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps

/-!
# Lifts of unit vectors to unit quaternions

The complex structure of the spinors of a vector field is right multiplication by the opposite of
the direction `n` of the field, which depends on the point.  A unit quaternion `r` with `r i = -n r`
turns it into right multiplication by the first imaginary unit.  There are two such lifts of `n`,
each smooth away from one point of the sphere.

## Main definitions

* `FurtherProofs.MonopoleKnot.hopfLift`: the two lifts.
* `FurtherProofs.MonopoleKnot.IsLifted`: the unit vectors at which a lift is smooth.

## Main results

* `FurtherProofs.MonopoleKnot.hopfLift_mul`: the law `r i = -n r`.
* `FurtherProofs.MonopoleKnot.exists_star_mul_eq`: two lifts differ by a complex number.
* `FurtherProofs.MonopoleKnot.eq_of_lift`: the derivative of a lift.
-/

open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open SeibergWitten (imQ imQ_re imQ_imI imQ_imJ imQ_imK imQCLM)

/-- A quaternion `w` with `w i = -n w`. -/
private def hopfVector (b : Bool) (n : Fin 3 → ℝ) : ℍ[ℝ] :=
  if b then 1 + imQ n * Complex.I else (1 - imQ n * Complex.I) * imQ (Pi.single 1 1)

private theorem mem_unitary {p : ℍ[ℝ]} (hp : p ≠ 0) : ‖p‖⁻¹ • p ∈ unitary ℍ[ℝ] := by
  have h : Quaternion.normSq (‖p‖⁻¹ • p) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), one_mul]
  exact Unitary.mem_iff.2 ⟨by rw [Quaternion.star_mul_self, h, Quaternion.coe_one],
    by rw [Quaternion.self_mul_star, h, Quaternion.coe_one]⟩

open scoped Classical in
/-- Unit quaternions which turn the first imaginary unit into the unit vector `-n`: one is smooth
where `n` is not the first unit vector, and one where it is not its opposite. -/
def hopfLift (b : Bool) (n : Fin 3 → ℝ) : unitary ℍ[ℝ] :=
  if h : hopfVector b n = 0 then 1 else ⟨‖hopfVector b n‖⁻¹ • hopfVector b n, mem_unitary h⟩

/-- The lift is smooth at the unit vector `n`. -/
def IsLifted (b : Bool) (n : Fin 3 → ℝ) : Prop := n ⬝ᵥ n = 1 ∧ n 0 ≠ if b then 1 else -1

variable {b : Bool} {n : Fin 3 → ℝ}

private theorem hopfVector_ne_zero (h : IsLifted b n) : hopfVector b n ≠ 0 := by
  refine fun h0 => h.2 ?_
  cases b
  · have h1 := congrArg QuaternionAlgebra.imJ h0
    simp [hopfVector, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 ⊢
    linarith
  · have h1 := congrArg QuaternionAlgebra.re h0
    simp [hopfVector, imQ_imI] at h1 ⊢
    linarith

/-- **The law of the lifts.** -/
theorem hopfLift_mul (h : IsLifted b n) :
    (hopfLift b n : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -(imQ n * hopfLift b n) := by
  have h1 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    rw [← h.1, dotProduct, Fin.sum_univ_three]
  have h2 : hopfVector b n * (Complex.I : ℍ[ℝ]) = -(imQ n * hopfVector b n) := by
    cases b <;> ext <;> simp [hopfVector, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith
  rw [hopfLift, dif_neg (hopfVector_ne_zero h), smul_mul_assoc, h2, mul_smul_comm, smul_neg]

theorem contDiffAt_hopfLift (h : IsLifted b n) :
    ContDiffAt ℝ ∞ (fun n => (hopfLift b n : ℍ[ℝ])) n := by
  have h0 := hopfVector_ne_zero h
  have h1 : ContDiff ℝ ∞ (hopfVector b) := by
    have h2 : ContDiff ℝ ∞ fun n : Fin 3 → ℝ => imQ n * (Complex.I : ℍ[ℝ]) :=
      imQCLM.contDiff.mul contDiff_const
    cases b
    · exact (contDiff_const.sub h2).mul contDiff_const
    · exact contDiff_const.add h2
  refine (((h1.contDiffAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul
    h1.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h1.continuous.continuousAt.eventually_ne h0] with m hm
  rw [hopfLift, dif_neg hm]
  rfl

/-- **Two lifts differ by a complex number.** -/
theorem exists_star_mul_eq {r s n : ℍ[ℝ]} (hn : n.re = 0) (hr : r * (Complex.I : ℍ[ℝ]) = -(n * r))
    (hs : s * (Complex.I : ℍ[ℝ]) = -(n * s)) : ∃ z : ℂ, star r * s = z := by
  have h1 : (Complex.I : ℍ[ℝ]) * star r = -(star r * n) := by
    have h2 := congrArg star hr
    have hI : star (Complex.I : ℍ[ℝ]) = -(Complex.I : ℍ[ℝ]) := by simp
    rw [star_mul, star_neg, star_mul, hI, Quaternion.star_eq_neg.2 hn, neg_mul, mul_neg] at h2
    exact neg_injective h2
  have h2 : (Complex.I : ℍ[ℝ]) * (star r * s) = star r * s * (Complex.I : ℍ[ℝ]) := by
    rw [← mul_assoc, h1, neg_mul, mul_assoc, mul_assoc, hs, mul_neg]
  generalize star r * s = w at h2
  have hJ := congrArg QuaternionAlgebra.imJ h2
  have hK := congrArg QuaternionAlgebra.imK h2
  simp at hJ hK
  exact ⟨⟨w.re, w.imI⟩, by ext <;> simp <;> linarith⟩

/-- **The derivative of a lift** `r` along a curve of unit vectors `n`. -/
theorem eq_of_lift {r : unitary ℍ[ℝ]} {r' n n' : ℍ[ℝ]}
    (h : (r : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -(n * r))
    (h' : r' * (Complex.I : ℍ[ℝ]) = -(n' * r + n * r')) (h0 : ⟪(r : ℍ[ℝ]), r'⟫ = 0) :
    r' = ⟪(r : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]), r'⟫ • (r * (Complex.I : ℍ[ℝ])) -
      (1 / 2 : ℝ) • (n' * n * r) := by
  set q := star (r : ℍ[ℝ]) * r' with hq
  have hr : r' = r * q := by rw [hq, ← mul_assoc, Unitary.mul_star_self_of_mem r.2, one_mul]
  have h1 : n' * n * r = -(r * ((Complex.I : ℍ[ℝ]) * q * (Complex.I : ℍ[ℝ]) + q)) := by
    have h2 : n' * r = r * ((Complex.I : ℍ[ℝ]) * q) - r * (q * (Complex.I : ℍ[ℝ])) := by
      have h3 : n * r' = -(r * ((Complex.I : ℍ[ℝ]) * q)) := by
        rw [← mul_assoc, h, neg_mul, neg_neg, mul_assoc, ← hr]
      rw [h3, hr, mul_assoc] at h'
      rw [h']
      abel
    have h3 : (Complex.I : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -1 := by ext <;> simp
    rw [mul_assoc, ← neg_eq_iff_eq_neg.2 h, mul_neg, ← mul_assoc, h2, sub_mul]
    simp only [mul_assoc, h3, mul_add, mul_neg, mul_one]
    abel
  have h2 : q = q.imI • (Complex.I : ℍ[ℝ]) +
      (1 / 2 : ℝ) • ((Complex.I : ℍ[ℝ]) * q * (Complex.I : ℍ[ℝ]) + q) := by
    have h3 : q.re = 0 := Eq.trans (by simp [hq, Quaternion.inner_def]) h0
    ext <;> simp [h3] <;> ring
  have h3 : ⟪(r : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]), r'⟫ = q.imI := by
    simp [hq, Quaternion.inner_def]
    ring
  rw [h3, h1, smul_neg, sub_neg_eq_add, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, ← h2, ← hr]

end FurtherProofs.MonopoleKnot
