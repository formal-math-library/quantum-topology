/-
Dehn surgery coefficients as functions of the complex length of the meridian.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoefficientMap
import Canon.Published2.DehnSurgery.Coefficient

/-!
# Dehn surgery coefficients for a given shape of the cusp

An end of a hyperbolic 3-manifold with the complex lengths `u` and `v` has the official coefficient
`Published2.DehnSurgery.IsCoefficient u v`. The proof of the theorem on hyperbolic Dehn surgery
writes `v = t * u` and computes the coefficient from `t` and `u`, with
`Canon.CoefficientMap.coefficient`, and the length `u` from `t` and the coefficient, with
`Canon.CoefficientMap.reciprocal`.

## Main results

* `Published2.Links.DehnSurgery.isCoefficient_iff`: the coefficient.
* `Published2.Links.DehnSurgery.isCoefficient_iff_reciprocal`: the length.
-/

noncomputable section

open Complex
open scoped OnePoint

namespace Published2.Links.DehnSurgery

open Canon.CoefficientMap Published2.DehnSurgery

/-- Two lengths are independent if the first is not zero and the quotient is not real. -/
theorem linearIndependent_mul_iff (t u : ℂ) :
    LinearIndependent ℝ ![u, t * u] ↔ u ≠ 0 ∧ t.im ≠ 0 := by
  refine ⟨fun h => ⟨h.ne_zero 0, fun ht => ?_⟩, fun ⟨hu, ht⟩ => LinearIndependent.pair_iff.2 ?_⟩
  · have h1 : t = (t.re : ℂ) := Complex.ext rfl (by simpa using ht)
    refine one_ne_zero (LinearIndependent.pair_iff.1 h (-t.re) 1 ?_).2
    rw [one_smul, neg_smul, real_smul, ← h1, neg_add_cancel]
  · intro r s h
    have h1 : (r + s * t : ℂ) = 0 := (mul_eq_zero.1 (by
      simp only [real_smul] at h
      linear_combination h : (r + s * t : ℂ) * u = 0)).resolve_right hu
    have h2 : s = 0 := by simpa [ht] using congrArg im h1
    subst h2
    exact ⟨by simpa using h1, rfl⟩

/-- **Dehn surgery coefficients**: the official coefficients of an end with the lengths `u` and
`t * u` are those that the proof computes from `t` and `u`, for all `t` that are not real. For real
`t` only the cusp, with `u = 0`, has an official coefficient, and it is the same. -/
theorem isCoefficient_iff (t u : ℂ) (d : OnePoint (ℝ × ℝ)) :
    IsCoefficient u (t * u) d ↔ (u = 0 ∨ t.im ≠ 0) ∧ coefficient t u = d := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [IsCoefficient, coefficient_zero, eq_comm]
  · simp only [IsCoefficient, linearIndependent_mul_iff, hu, false_and, false_or, ne_eq,
      not_false_eq_true, true_and, coefficient_of_ne_zero t hu]
    refine and_congr_right fun ht => ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, h⟩
      exact congrArg _ ((realCoords_eq_iff ht hu a b).1 (by rw [mul_comm u t, h])).symm
    · rintro rfl
      exact ⟨_, _, rfl, by rw [mul_comm t u, (realCoords_eq_iff ht hu _ _).2 rfl]⟩

/-- **The length of the meridian**: if `t` is not real, the ends with lengths `u` and `t * u` and
with the official coefficient `d` are those with the length `u` that the proof computes from `t` and
`d`, for all `d` apart from `(0, 0)`, which is the coefficient of no end. -/
theorem isCoefficient_iff_reciprocal {t : ℂ} (ht : t.im ≠ 0) (u : ℂ) (d : OnePoint (ℝ × ℝ)) :
    IsCoefficient u (t * u) d ↔ d ≠ ((0 : ℝ), (0 : ℝ)) ∧ reciprocal t d = u := by
  rw [isCoefficient_iff]
  constructor
  · rintro ⟨-, rfl⟩
    exact ⟨coefficient_ne_zero ht u, reciprocal_coefficient ht u⟩
  · rintro ⟨hd, rfl⟩
    obtain ⟨w, rfl⟩ := exists_coefficient_eq ht hd
    exact ⟨.inr ht, by rw [reciprocal_coefficient ht]⟩

end Published2.Links.DehnSurgery

end
