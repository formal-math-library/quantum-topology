/-
An oriented plane is determined up to orientation by its reflection.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFamily

/-!
# Determination of a plane

Two oriented planes with the same reflection are equal or opposite.

## Main results

* `Hyperbolic.Wall.eq_or_eq_neg_of_refl_eq`: planes with one reflection.
-/

noncomputable section

namespace Hyperbolic.Wall

/-- Two planes with one reflection are equal or opposite. -/
theorem eq_or_eq_neg_of_refl_eq {u v : Wall} (h : u.refl = v.refl) : v = u ∨ v = u.neg := by
  have hlin : ∀ p, v.value p = u.inner v * u.value p := fun p => by
    have h₁ := value_refl u v p
    rw [h, value_refl_self] at h₁
    linarith
  by_cases h0 : ∀ p, u.value p = 0
  · exact Or.inl (ext_of_value fun p => by rw [hlin, h0 p, mul_zero])
  obtain ⟨p, hp⟩ := not_forall.1 h0
  have hlin' : ∀ q, u.value q = u.inner v * v.value q := fun q => by
    have h₁ := value_refl v u q
    rw [← h, value_refl_self, inner_comm v u] at h₁
    linarith
  have hc : u.inner v * u.inner v = 1 := by
    refine mul_right_cancel₀ hp ?_
    rw [one_mul, mul_assoc, ← hlin, ← hlin']
  rcases mul_self_eq_one_iff.1 hc with hc | hc
  · exact Or.inl (ext_of_value fun q => by rw [hlin, hc, one_mul])
  · exact Or.inr (ext_of_value fun q => by rw [hlin, hc, value_neg, neg_one_mul])

end Hyperbolic.Wall

end
