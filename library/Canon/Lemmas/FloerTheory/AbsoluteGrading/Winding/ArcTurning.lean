/-
The turning of an embedded arc of the plane and that of its secants from the two ends.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Increment
import Canon.Lemmas.Teichmuller.Umlaufsatz

/-!
# The turning of an embedded arc

The secants of a regular arc without double points form a field without zeros on the square of
pairs of times, with the velocity on the diagonal.  So the turning of the velocity is that of the
secants from the start and of the secants to the end.

## Main results

* `FloerTheory.AbsoluteGrading.increment_deriv_eq_secants`: the turning of an embedded arc.
-/

open Set Complex Teichmuller.Umlaufsatz FloerAnalysis.Increment
open scoped ContDiff Interval

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {c : ℝ → ℂ} {a b m : ℝ}

/-- The mean slope does not depend on the order of the times. -/
theorem meanSlope_comm (hc : ContDiff ℝ 1 c) (s t : ℝ) : meanSlope c s t = meanSlope c t s := by
  rcases eq_or_ne s t with rfl | h
  · rfl
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)) ?_
  rw [sub_mul_meanSlope hc, ← neg_sub (c s), ← sub_mul_meanSlope hc t s]
  push_cast
  ring

/-- The secants of an arc without double points do not vanish. -/
theorem meanSlope_ne_zero (hc : ContDiff ℝ 1 c) {I : Set ℝ} (hreg : ∀ t ∈ I, deriv c t ≠ 0)
    (hinj : InjOn c I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : meanSlope c s t ≠ 0 := by
  rcases eq_or_ne s t with rfl | h
  · rw [meanSlope_self]
    exact hreg s hs
  intro e
  have := sub_mul_meanSlope hc s t
  rw [e, mul_zero] at this
  exact h (hinj hs ht (sub_eq_zero.1 this.symm).symm)

/-- **The turning of an embedded arc** is that of the secants from its start and to its end. -/
theorem increment_deriv_eq_secants (hc : ContDiff ℝ 1 c) (hreg : ∀ t ∈ uIcc a b, deriv c t ≠ 0)
    (hinj : InjOn c (uIcc a b)) :
    increment (deriv c) a b =
      increment (meanSlope c a) a b + increment (meanSlope c b) a b := by
  have h := increment_diagonal (F := fun p => meanSlope c p.1 p.2) (a := a) (b := b)
    (continuous_meanSlope hc).continuousOn fun p hp => meanSlope_ne_zero hc hreg hinj hp.1 hp.2
  simp only [meanSlope_self] at h
  rw [h, increment_congr fun x _ => meanSlope_comm hc x a]

end FloerTheory.AbsoluteGrading
