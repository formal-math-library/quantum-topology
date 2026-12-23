import Canon.Lemmas.Links2.Proofs.BirthDeath.Cubic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthLimit

/-!
# The cubic family of a birth in three variables

`Canon.BirthModel.cubic s s'` is the family `u³ / 3 + τ u + s v² + s' w²`. It is the standard family
`Published2.BirthDeath.unfolding` in other linear coordinates exactly when `s` and `s'` are not
zero.
-/

open Canon.BirthModel

namespace Published2.Links.BirthDeath

/-- **The cubic family in three variables.** There are an index `k ≤ 2`, a positive number `c` and
an invertible linear map `L` of `ℝ³` such that `Canon.BirthModel.cubic s s' τ` is the member `c τ`
of the standard family of index `k` after `L`, for all parameters `τ`, exactly when `s` and `s'` are
not zero. -/
theorem exists_cubic_eq_unfolding_iff_three (s s' : ℝ) :
    (∃ k ≤ 2, ∃ c > 0, ∃ L : Space ≃ₗ[ℝ] Space, ∀ τ p,
      cubic s s' τ p = Published2.BirthDeath.unfolding 2 k (c * τ) (L p)) ↔ s ≠ 0 ∧ s' ≠ 0 := by
  have h (τ p) : cubic s s' τ p = HandleCalculus.BirthModel.cubic ![s, s'] τ p :=
    congrArg (p 0 ^ 3 / 3 + τ * p 0 + ·)
      (Fin.sum_univ_two fun i => ![s, s'] i * p i.succ ^ 2).symm
  simp only [h]
  exact (exists_cubic_eq_unfolding_iff ![s, s']).trans (by simp [Fin.forall_fin_two])

end Published2.Links.BirthDeath
