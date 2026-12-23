/-
The angles of the loops around the exceptional fibres.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The angles of the classes

For a multiplicity `p` and a number `q` prime to it, the unit quaternions `X` with
`X ^ p = (-1) ^ (m q)` that are not central have real parts `cos (π v q / p)` for exactly one `v`
in `(0, p)` of the parity of `m`.

## Main results

* `Gauge.SeifertLeadingTerm.exists_cos_eq`: existence of `v`.
* `Gauge.SeifertLeadingTerm.eq_of_cos_eq`: uniqueness.
* `Gauge.SeifertLeadingTerm.pow_mul_zpow_eq_one`: the relation holds for these real parts.
-/

noncomputable section

open Real
open scoped Quaternion

namespace Gauge.SeifertLeadingTerm

variable {p : ℕ} {q : ℤ}

/-- The angle `k π / p` of a root of `(-1) ^ (m q)` is a multiple `v q π / p` up to sign and
periods, with `v` in `(0, p)` of the parity of `m`. -/
theorem exists_cos_eq (hpq : IsCoprime q p) {k m : ℕ} (hm : m ≤ 1) (hk : 0 < k) (hkp : k < p)
    (heven : Even (k : ℤ) ↔ Even ((m : ℤ) * q)) :
    ∃ v : ℕ, 0 < v ∧ v < p ∧ v % 2 = m ∧ cos (π * v * q / p) = cos (k * π / p) := by
  obtain ⟨c, e, hce⟩ := hpq
  obtain ⟨j, n, hn, hw⟩ : ∃ j n : ℤ, (c * k + j * p) * q = k + 2 * n * p ∧
      (Even (c * k + j * p) ↔ Even (m : ℤ)) := by
    rcases Int.even_or_odd q with hq | hq
    · have hp : Odd (p : ℤ) := by
        rw [← Int.not_even_iff_odd]
        intro h
        have := congrArg Even hce
        simp [Int.even_add, hq, h] at this
      have hk2 : Even (k : ℤ) := heven.2 (hq.mul_left _)
      obtain ⟨n, hn⟩ : Even (((m : ℤ) + c * k) * q - e * k) :=
        (hq.mul_left _).sub (hk2.mul_left _)
      refine ⟨(m : ℤ) + c * k, n, by linear_combination (k : ℤ) * hce + (p : ℤ) * hn, ?_⟩
      simp [Int.even_add, Int.even_mul, hk2, Int.not_even_iff_odd.2 hp]
    · obtain ⟨n, hn⟩ : Even (e * k * q - e * k) := by
        simp [Int.even_sub, Int.even_mul, Int.not_even_iff_odd.2 hq]
      refine ⟨e * k, n, by linear_combination (k : ℤ) * hce + (p : ℤ) * hn, ?_⟩
      have h1 : ¬ Even (c + e * p) := by
        have := congrArg Even hce
        simpa [Int.even_add, Int.even_mul, Int.not_even_iff_odd.2 hq] using this
      rw [show c * k + e * k * p = (c + e * p) * k by ring, Int.even_mul, or_iff_right h1, heven,
        Int.even_mul, or_iff_left (Int.not_even_iff_odd.2 hq)]
  set w := c * k + j * p
  have hp0 : (0 : ℤ) < p := by omega
  have hr0 : 0 ≤ w % (2 * p) := Int.emod_nonneg _ (by omega)
  have hr2 : w % (2 * p) < 2 * p := Int.emod_lt_of_pos _ (by omega)
  have hwr : w = w % (2 * p) + 2 * p * (w / (2 * p)) := (Int.emod_add_mul_ediv _ _).symm
  have hrne : w % (2 * p) ≠ 0 ∧ w % (2 * p) ≠ p := by
    constructor <;> intro h <;> rw [h] at hwr
    · have hdvd : (p : ℤ) ∣ (k : ℤ) := ⟨2 * (w / (2 * p)) * q - 2 * n, by
        rw [hwr] at hn; linear_combination -hn⟩
      exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)
    · have hdvd : (p : ℤ) ∣ (k : ℤ) := ⟨(1 + 2 * (w / (2 * p))) * q - 2 * n, by
        rw [hwr] at hn; linear_combination -hn⟩
      exact absurd (Int.le_of_dvd (by omega) hdvd) (by omega)
  obtain ⟨σ, T, hσ, hv0, hvp⟩ : ∃ σ T : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * w + 2 * p * T ∧
      σ * w + 2 * p * T < p := by
    rcases lt_or_gt_of_ne hrne.2 with h | h
    · exact ⟨1, -(w / (2 * p)), Or.inl rfl, by linarith [lt_of_le_of_ne hr0 (Ne.symm hrne.1)],
        by linarith⟩
    · exact ⟨-1, 1 + w / (2 * p), Or.inr rfl, by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv0.le
  refine ⟨v, by omega, by omega, ?_, ?_⟩
  · have h1 : Even (v : ℤ) ↔ Even (m : ℤ) := by
      rw [← hv]
      rcases hσ with rfl | rfl <;> simp [Int.even_add, hw]
    rw [Int.even_coe_nat, Int.even_coe_nat, Nat.even_iff, Nat.even_iff] at h1
    omega
  · have hvR : (v : ℝ) = σ * w + 2 * p * T := by exact_mod_cast hv.symm
    have hnR : (w : ℝ) * q = k + 2 * n * p := by exact_mod_cast hn
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    have key : π * v * q / p = σ * (k * π / p) + ((σ * n + T * q : ℤ) : ℝ) * (2 * π) := by
      rw [hvR]
      field_simp
      push_cast
      linear_combination (σ : ℝ) * hnR
    rw [key, cos_add_int_mul_two_pi]
    rcases hσ with rfl | rfl <;> simp

/-- The number `v` is determined by the cosine and the parity. -/
theorem eq_of_cos_eq (hpq : IsCoprime q p) {v v' : ℕ} (hv : 0 < v ∧ v < p)
    (hv' : 0 < v' ∧ v' < p) (hpar : v % 2 = v' % 2)
    (h : cos (π * v * q / p) = cos (π * v' * q / p)) : v = v' := by
  have hp : (p : ℝ) ≠ 0 := by norm_cast; omega
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 h
  rcases hk with hk | hk
  · have hR : ((v' : ℤ) * q : ℝ) = ((2 * k * p + v * q : ℤ) : ℝ) := by
      field_simp at hk
      push_cast
      nlinarith [pi_pos]
    have hdvd : (p : ℤ) ∣ q * ((v' : ℤ) - v) := ⟨2 * k, by
      have : (v' : ℤ) * q = 2 * k * p + v * q := by exact_mod_cast hR
      linear_combination this⟩
    have := Int.eq_zero_of_abs_lt_dvd (hpq.symm.dvd_of_dvd_mul_left hdvd)
      (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · have hR : ((v' : ℤ) * q : ℝ) = ((2 * k * p - v * q : ℤ) : ℝ) := by
      field_simp at hk
      push_cast
      nlinarith [pi_pos]
    have hI : (v' : ℤ) * q = 2 * k * p - v * q := by exact_mod_cast hR
    obtain ⟨c, hc⟩ : (p : ℤ) ∣ (v' : ℤ) + v :=
      hpq.symm.dvd_of_dvd_mul_left
        (show (p : ℤ) ∣ q * ((v' : ℤ) + v) from ⟨2 * k, by linear_combination hI⟩)
    obtain rfl : c = 1 := by nlinarith [hv.1, hv.2, hv'.1, hv'.2]
    have hp2 : Even (p : ℤ) := by
      rw [Int.even_coe_nat, Nat.even_iff]
      omega
    have hq2 : Even q := ⟨k, mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0)
      (by linear_combination hI - q * hc)⟩
    exact absurd (hpq.isUnit_of_dvd' hq2.two_dvd hp2.two_dvd) (by decide)

/-- A unit quaternion with the real part of the class satisfies the relation of the fibre. -/
theorem pow_mul_zpow_eq_one {X : ℍ[ℝ]} (hX : Quaternion.normSq X = 1) (hp : p ≠ 0) {v m : ℕ}
    (hvm : v % 2 = m) {α : ℤ} (hre : X.re = cos (π * v * (-α : ℤ) / p)) :
    X ^ p * ((((-1) ^ m : ℝ)) : ℍ[ℝ]) ^ α = 1 := by
  obtain ⟨n, hre', hn⟩ : ∃ n : ℕ, X.re = cos (((v * n : ℕ) : ℝ) * π / p) ∧
      (Even (n : ℤ) ↔ Even α) := by
    obtain ⟨n, rfl | rfl⟩ := α.eq_nat_or_neg
    · refine ⟨n, ?_, Iff.rfl⟩
      rw [hre, ← cos_neg]
      congr 1
      push_cast
      ring
    · refine ⟨n, ?_, by simp⟩
      rw [hre]
      congr 1
      push_cast
      ring
  rw [Quaternion.pow_eq_neg_one_pow_of_re_eq_cos hX hp hre',
    show ((((-1) ^ m : ℝ)) : ℍ[ℝ]) = (-1) ^ m by simp, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ (by norm_num)]
  refine Even.neg_one_zpow ?_
  have hvm' : Even (v : ℤ) ↔ Even (m : ℤ) := by
    rw [Int.even_coe_nat, Int.even_coe_nat, Nat.even_iff, Nat.even_iff]
    omega
  rw [Nat.cast_mul, Int.even_add, Int.even_mul, Int.even_mul, hvm', hn]

end Gauge.SeifertLeadingTerm
