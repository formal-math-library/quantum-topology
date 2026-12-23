import Canon.Lemmas.Teichmuller.Penner.CuspOrder
import Canon.Published2.Penner.Horocycle

/-!
# Centres of horocycles on the unit circle

## Main statements

* `Published2.Links.Teichmuller.horoCentre_eq`: the point of the unit circle at the centre of a
  horocycle is the Cayley image of the official centre, which lies on the boundary of the upper
  half-plane.
-/

namespace Published2.Links.Teichmuller

open Complex

/-- **Centres of horocycles.** The map `x ↦ (x - i) / (x + i)`, `∞ ↦ 1` of the boundary of the upper
half-plane to the unit circle sends the official centre of the horocycle of a non-zero vector to its
centre on the unit circle. -/
theorem horoCentre_eq {w : ℝ × ℝ} (hw : w ≠ 0) : _root_.Teichmuller.horoCentre w =
    (Published2.Penner.horocycleCentre ![w.1, w.2]).elim 1 fun x => (x - I) / (x + I) := by
  have h := _root_.Teichmuller.ofReal_add_ofReal_mul_I_ne_zero hw
  rw [_root_.Teichmuller.horoCentre]
  by_cases h2 : w.2 = 0
  · have hc : Published2.Penner.horocycleCentre ![w.1, w.2] = OnePoint.infty := if_pos h2
    rw [h2, ofReal_zero, zero_mul, add_zero] at h
    rw [hc, OnePoint.elim_infty, h2, ofReal_zero, zero_mul, sub_zero, add_zero, div_self h]
  · have hc : Published2.Penner.horocycleCentre ![w.1, w.2] = (w.1 / w.2 : ℝ) := if_neg h2
    have h2' : (w.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2
    rw [hc, OnePoint.elim_some, ofReal_div, ← mul_div_mul_right (w.1 / w.2 - I) _ h2']
    simp [sub_mul, add_mul, div_mul_cancel₀ _ h2', mul_comm I]

end Published2.Links.Teichmuller
