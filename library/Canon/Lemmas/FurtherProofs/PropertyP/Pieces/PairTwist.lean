/-
The quaternions of the changes of two signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# The quaternions of the changes of two signs

## Main results

* `FurtherProofs.PropertyP.eq_of_pairTwist_mul`: two changes of signs with anticommuting
  quaternions generate all of them.
* `FurtherProofs.PropertyP.eq_one_of_pairTwist`: only the trivial change has a real quaternion.
-/

open scoped Quaternion

namespace FurtherProofs.PropertyP

/-- Two changes of signs with anticommuting quaternions are different, and not trivial. -/
theorem ne_of_pairTwist_mul {g h : Fin 2 → ℤˣ}
    (hq : pairTwist g * pairTwist h = -(pairTwist h * pairTwist g)) : g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h := by
  have h0 : ∀ v : ℍ[ℝ], ‖v‖ = 1 → v ≠ -v := fun v hv h => by
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel v
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at hv
    exact zero_ne_one hv
  have h1 : pairTwist 1 = 1 := by simp [pairTwist]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [h1, one_mul, mul_one] at hq
    exact h0 _ (norm_pairTwist h) hq
  · rintro rfl
    rw [h1, one_mul, mul_one] at hq
    exact h0 _ (norm_pairTwist g) hq
  · rintro rfl
    exact h0 _ (by rw [norm_mul, norm_pairTwist, one_mul]) hq

/-- Two changes of signs with anticommuting quaternions generate all of them. -/
theorem eq_of_pairTwist_mul {g h : Fin 2 → ℤˣ}
    (hq : pairTwist g * pairTwist h = -(pairTwist h * pairTwist g)) (x : Fin 2 → ℤˣ) :
    x = 1 ∨ x = g ∨ x = h ∨ x = g * h := by
  obtain ⟨hg, hh, hgh⟩ := ne_of_pairTwist_mul hq
  clear hq
  revert g h x
  decide

/-- Only the trivial change of signs has a real quaternion. -/
theorem eq_one_of_pairTwist {g : Fin 2 → ℤˣ} (h : pairTwist g = 1 ∨ pairTwist g = -1) : g = 1 := by
  have h0 : |(pairTwist g).re| = 1 := by rcases h with h | h <;> simp [h]
  by_contra hg
  have h1 : ¬(g 0 = 1 ∧ g 1 = 1) := fun h => hg (funext fun i => by fin_cases i; exacts [h.1, h.2])
  rw [pairTwist, Quaternion.re_mul] at h0
  by_cases h2 : g 0 = 1 <;> by_cases h3 : g 1 = 1 <;> simp_all [unitI, unitJ]

end FurtherProofs.PropertyP
