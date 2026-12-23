/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Homfly.FramedSkein.Cables.SwitchSeries
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveRecursion

/-!
# Newton's identities in the skein of the annulus

The closed curves with crossings of one sign are determined by the power sums through the
identities of Newton.

## Main results

* `Homfly.FramedAnnulus.newton_first`, `Homfly.FramedAnnulus.newton_last`: the identities for
  `A_(0,m-1)` and `A_(m-1,0)`.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open Finset EllipticHall

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The curve `A_(i,k-1-i)` at the parameters `v`, `s`. -/
abbrev curve (k i : ℕ) : AnnulusAlgebra v s :=
  closure _ _ _ (crossingWord k i)

/-- The power sum times the difference. -/
theorem qDiff_smul_powerSum (hs : ∀ n : ℤ, n ≠ 0 → qDiff s n ≠ 0) {k : ℕ} (hk : 0 < k) :
    qDiff s k • powerSum v s k =
      ((s : K) - ↑s⁻¹) • ∑ i ∈ range k, curve v s k i := by
  have h1 := qDiff_one_mul_qInt s k
  have h0 : QuantumGroup.qInt s (k : ℤ) ≠ 0 := fun e => by
    rw [e, mul_zero] at h1
    exact hs k (by omega) h1.symm
  rw [powerSum, smul_smul, ← h1, mul_assoc, mul_inv_cancel₀ h0, mul_one, qDiff, zpow_one,
    zpow_neg_one]

variable (hs : ∀ n : ℤ, n ≠ 0 → qDiff s n ≠ 0)

include hs in
/-- **Newton's identity for the curves with negative crossings only.** -/
theorem newton_first {m : ℕ} (hm : 0 < m) :
    ((m : K) * qDiff s 1) • curve v s m 0 = qDiff s m • powerSum v s m -
      ∑ k ∈ Ico 1 m, (qDiff s 1 * qDiff s k) • (powerSum v s k * curve v s (m - k) 0) := by
  let : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  have h := Cables.natCast_mul_first (algebraMap K (AnnulusAlgebra v s) ((s : K) - ↑s⁻¹))
    (curve v s) (fun m i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, m = i + 1 + (j + 1) := ⟨m - i - 2, by omega⟩
      rw [← Algebra.smul_def, show i + 1 + (j + 1) - (i + 1) = j + 1 by omega]
      exact closure_crossingWord_succ_sub _ _ _ i j) hm
  have h1 : qDiff s 1 = (s : K) - ↑s⁻¹ := by simp [qDiff]
  rw [mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul K, nsmul_eq_mul, h, smul_sub, h1,
    qDiff_smul_powerSum v s hs hm, ← Algebra.smul_def]
  rw [smul_sum (s := Ico 1 m), smul_sum (s := Ico 1 m)]
  refine congrArg _ (sum_congr rfl fun k hk => ?_)
  rw [← smul_smul _ (qDiff s k), ← smul_mul_assoc (qDiff s k),
    qDiff_smul_powerSum v s hs (mem_Ico.1 hk).1, smul_mul_assoc]

include hs in
/-- **Newton's identity for the curves with positive crossings only.** -/
theorem newton_last {m : ℕ} (hm : 0 < m) :
    ((m : K) * qDiff s 1) • curve v s m (m - 1) = qDiff s m • powerSum v s m +
      ∑ k ∈ Ico 1 m,
        (qDiff s 1 * qDiff s k) • (powerSum v s k * curve v s (m - k) (m - k - 1)) := by
  let : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  have h := Cables.natCast_mul_last (algebraMap K (AnnulusAlgebra v s) ((s : K) - ↑s⁻¹))
    (curve v s) (fun m i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, m = i + 1 + (j + 1) := ⟨m - i - 2, by omega⟩
      rw [← Algebra.smul_def, show i + 1 + (j + 1) - (i + 1) = j + 1 by omega]
      exact closure_crossingWord_succ_sub _ _ _ i j) hm
  have h1 : qDiff s 1 = (s : K) - ↑s⁻¹ := by simp [qDiff]
  rw [mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul K, nsmul_eq_mul, h, smul_add, h1,
    qDiff_smul_powerSum v s hs hm, ← Algebra.smul_def]
  rw [smul_sum (s := Ico 1 m), smul_sum (s := Ico 1 m)]
  refine congrArg _ (sum_congr rfl fun k hk => ?_)
  rw [← smul_smul _ (qDiff s k), ← smul_mul_assoc (qDiff s k),
    qDiff_smul_powerSum v s hs (mem_Ico.1 hk).1, smul_mul_assoc]

end Homfly.FramedAnnulus
