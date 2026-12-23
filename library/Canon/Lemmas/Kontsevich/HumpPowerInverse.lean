/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.FramedTerms

/-!
# The correction at the maxima as an inverse power

On a strand with `n` maxima the Kontsevich integral of a framed tangle is corrected by the inverse
of the `n`-th power of the framed integral of the hump.

## Main results

* `Kontsevich.stringLinkIntegral.forall_eq_humpPower_iff`: the correction is this inverse.
-/

namespace Kontsevich.stringLinkIntegral

open Jacobi ChordDiagram

/-- **The correction at `n` maxima** is the inverse of the `n`-th power of the framed integral of
the hump: a series of chord diagrams on a circle has its terms exactly when its product with this
power is `1`. -/
theorem forall_eq_humpPower_iff {n : ℕ} {x : Space.Completed ℂ 1} :
    (∀ e, ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1) = humpPower n e) ↔
      x * framedIntegral hump 0 ^ n = 1 := by
  have hu := isUnit_framedIntegral_hump.pow n
  have h : x * framedIntegral hump 0 ^ n = 1 ↔ x = Ring.inverse (framedIntegral hump 0) ^ n := by
    rw [Ring.inverse_pow]
    exact ⟨fun h => by rw [← one_mul (Ring.inverse _), ← h, Ring.mul_inverse_cancel_right _ _ hu],
      fun h => by rw [h, Ring.inverse_mul_cancel _ hu]⟩
  have hp (e : ℕ) : humpPower n e = ofChordSpace ℂ
      ((Ring.inverse (framedIntegral hump 0) ^ n) e : ChordDiagram.Space ℂ 1) := by
    rw [humpPower, framedIntegral_knot_zero]
  rw [h]
  refine ⟨fun h => funext fun e => Subtype.ext (ofChordSpace_injective ℂ ((h e).trans (hp e))), ?_⟩
  rintro rfl e
  exact (hp e).symm

end Kontsevich.stringLinkIntegral
