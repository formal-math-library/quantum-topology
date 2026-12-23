/-
The cuspidal curve of the proofs and the official cuspidal cubic.
-/
import Canon.Other.Proofs.Lemmas.Topology.CubicCovering
import Canon.Published2.PlaneCurve.CuspidalCubic

/-!
# The cuspidal curve of the proofs and the official cuspidal cubic

In the proofs the parameters `(z, w)` for which the cubic `X³ - 3zX + 2w` has a multiple root form
the curve of the points `(x², x³)`.  This is the complex cuspidal cubic.

## Main results

* `Published2.Links.CuspidalCubic.cuspCurve_eq`: the two curves agree.
-/

namespace Published2.Links.CuspidalCubic

/-- **The cuspidal curves agree**: the curve of the points `(x², x³)` is the complex cuspidal cubic,
the set of the points `(z, w)` with `w² = z³`. -/
theorem cuspCurve_eq : Canon.cuspCurve = PlaneCurve.cuspidalCubic ℂ := by
  ext ⟨z, w⟩
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (pow_mul' x 2 3).symm.trans (pow_mul x 2 3)
  · have h' : w ^ 2 = z ^ 3 := h
    rcases eq_or_ne z 0 with rfl | hz
    · obtain rfl : w = 0 := by simpa using h'
      exact ⟨0, by simp⟩
    · refine ⟨w / z, Prod.ext ?_ ?_⟩
      · change (w / z) ^ 2 = z
        rw [div_pow, h']
        field_simp
      · change (w / z) ^ 3 = w
        rw [div_pow, ← h']
        field_simp

end Published2.Links.CuspidalCubic
