/-
The twist of an annulus.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The twist of an annulus

The twist of the plane keeps the norm, is smooth off the origin and has the conjugate twist as its
inverse.  The twist of an annulus in a manifold is the twist of the plane in the coordinates of the
annulus.

## Main results

* `FurtherProofs.ContactClass.contDiffAt_planeTwist`
* `FurtherProofs.ContactClass.annulusTwist_apply`
-/

open scoped ContDiff ComplexConjugate
open Set Complex

namespace FurtherProofs.ContactClass

/-- The twist keeps the norm. -/
@[simp]
theorem norm_planeTwist (z : ℂ) : ‖planeTwist z‖ = ‖z‖ := by
  rw [planeTwist, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]

/-- The twist keeps the points off the annulus. -/
theorem planeTwist_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1 ∨ 2 ≤ ‖z‖) : planeTwist z = z := by
  rcases hz with hz | hz
  · rw [planeTwist, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [planeTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one, ofReal_mul,
      ofReal_ofNat, neg_mul, exp_neg, exp_two_pi_mul_I, inv_one, one_mul]

/-- The conjugate twist is the inverse of the twist. -/
theorem planeTwist_conj_planeTwist (z : ℂ) : planeTwist (conj (planeTwist z)) = conj z := by
  rw [planeTwist, RCLike.norm_conj, norm_planeTwist, planeTwist, map_mul, ← exp_conj, ← mul_assoc,
    ← exp_add, map_mul, map_neg, conj_ofReal, conj_I, neg_mul_neg, neg_mul, neg_add_cancel,
    exp_zero, one_mul]

/-- The twist is smooth off the origin. -/
theorem contDiffAt_planeTwist {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ planeTwist z := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => 2 * Real.pi * Real.smoothTransition (‖z‖ - 1)) z :=
    contDiffAt_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z
      ((contDiffAt_norm ℝ hz).sub contDiffAt_const))
  exact (((ofRealCLM.contDiff.contDiffAt.comp z h).neg.mul contDiffAt_const).cexp).mul contDiffAt_id

variable {M : Type*} {A : ℂ → M}

/-- The twist of an annulus in its coordinates. -/
theorem annulusTwist_apply (hA : InjOn A {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3}) {z : ℂ} (h : 1 / 2 < ‖z‖)
    (h' : ‖z‖ < 3) : annulusTwist A (A z) = A (planeTwist z) := by
  rw [annulusTwist]
  split_ifs with h0
  · obtain ⟨h1, h2, h3⟩ := h0.choose_spec
    rw [hA ⟨by linarith, by linarith⟩ ⟨h, h'⟩ h3]
  · rw [planeTwist_eq_self]
    by_contra! hz
    exact h0 ⟨z, hz.1.le, hz.2.le, rfl⟩

/-- The twist of an annulus keeps the points off the annulus. -/
theorem annulusTwist_eq_self {q : M} (h : ∀ z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → A z ≠ q) :
    annulusTwist A q = q :=
  dif_neg fun ⟨z, h1, h2, h3⟩ => h z h1 h2 h3

end FurtherProofs.ContactClass
