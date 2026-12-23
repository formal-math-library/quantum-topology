/-
The correction terms of the surgeries on the unknot.
-/
import Canon.Lemmas.FloerLinks.Greene.ShiftTorsion
import Canon.Published2.LensSpaceCorrection.Recursion

/-!
# The correction terms of the surgeries on the unknot

The greatest shifts of a linear lattice are compared in the proofs with the numbers
`FloerLinks.Greene.slopeShift p i`.  Officially these are the correction terms of the lens space
`L(p, 1)`, the result of surgery on the unknot with framing `p`.

## Main results

* `Published2.Links.LensSpace.slopeShift_eq_unknotCorrection`: the two agree for every `p ≥ 1`.
-/

namespace Published2.Links.LensSpace

/-- For every framing `p ≥ 1` and every class `i` the shift of slope `p` in the proofs is the
official correction term of `L(p, 1)`. -/
theorem slopeShift_eq_unknotCorrection {p : ℕ} (hp : p ≠ 0) (i : ℤ) :
    FloerLinks.Greene.slopeShift p i = LensSpaceCorrection.unknotCorrection p i := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [FloerLinks.Greene.slopeShift, LensSpaceCorrection.unknotCorrection]
  field_simp

end Published2.Links.LensSpace
