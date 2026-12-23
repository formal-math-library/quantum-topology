import Canon.Lemmas.Links2.Proofs.BirthDeath.Cubic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel

/-!
# The compactly supported family of a birth

The functions `HandleCalculus.BirthModel.height s m` on `ℝⁿ⁺¹` have two critical points near the
origin, and for `m = 0` they agree far away with a function without critical points.  They are
members of the standard family `Published2.BirthDeath.unfolding` in other coordinates, with a
parameter that depends on the point.  In three variables this is `Canon.BirthModel.height`.

## Main results

* `Published2.Links.BirthDeath.exists_height_eq_unfolding_iff`: all dimensions.
* `Published2.Links.BirthDeath.exists_height_eq_unfolding_iff_three`: three variables.
-/

open HandleCalculus BirthModel

noncomputable section

namespace Published2.Links.BirthDeath

variable {n : ℕ}

/-- **The family of a birth with compact support is the standard family in other coordinates**, its
parameter depending on the point.  Let `s` be `n` real coefficients.  There are an index `k ≤ n`, a
positive number `c` and an invertible linear map `L` of `ℝⁿ⁺¹` such that the value of
`HandleCalculus.BirthModel.height s m` at `p` is that of the member `c * coeff m p` of the standard
family of index `k` at `L p`, for all `m` and `p`, exactly when no coefficient is zero. -/
theorem exists_height_eq_unfolding_iff (s : Fin n → ℝ) :
    (∃ k ≤ n, ∃ c > 0, ∃ L : Space n ≃ₗ[ℝ] Space n, ∀ m p,
      height s m p = Published2.BirthDeath.unfolding n k (c * coeff m p) (L p)) ↔
        ∀ i, s i ≠ 0 := by
  rw [← exists_cubic_eq_unfolding_iff]
  refine exists_congr fun k => and_congr_right fun _ => exists_congr fun c => and_congr_right
    fun _ => exists_congr fun L => ⟨fun h τ x => ?_, fun h m p => h _ p⟩
  -- far from the origin the coefficient takes all values
  have hfar : ∀ τ (p : Space n), 2048 ≤ ‖p‖ ^ 2 →
      cubic s τ p = Published2.BirthDeath.unfolding n k (c * τ) (L p) := fun τ p hp => by
    have := h ((1 - τ) / 2) p
    rwa [height, show coeff ((1 - τ) / 2) p = τ by rw [coeff, cutoff_eq_zero hp]; ring] at this
  rcases eq_or_ne x 0 with rfl | hx
  · simp [cubic, transForm, Published2.BirthDeath.unfolding]
  -- on a line through the origin both sides are polynomials
  obtain ⟨t, ht, htx⟩ : ∃ t : ℝ, 0 < t ∧ 2048 ≤ t ^ 2 * ‖x‖ ^ 2 :=
    ⟨46 / ‖x‖, by positivity, by rw [div_pow, div_mul_cancel₀ _ (by positivity)]; norm_num⟩
  have key : ∀ τ a : ℝ, 1 ≤ a → cubic s τ ((a * t) • x) =
      Published2.BirthDeath.unfolding n k (c * τ) ((a * t) • L x) := fun τ a ha => by
    rw [← map_smul]
    refine hfar τ _ (htx.trans ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
    have : 1 ≤ a ^ 2 := one_le_pow₀ ha
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖x‖)]
  set U := ∑ i : Fin n, if (i : ℕ) < k then -L x i.succ ^ 2 else L x i.succ ^ 2 with hU
  have hc : ∀ τ r, cubic s τ (r • x) =
      r * (r ^ 2 * (x 0 ^ 3 / 3) + τ * x 0 + r * transForm s x) := fun τ r => by
    have : transForm s (r • x) = r ^ 2 * transForm s x := by
      simp only [transForm, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [cubic, this, PiLp.smul_apply, smul_eq_mul]
    ring
  have hu : ∀ σ r, Published2.BirthDeath.unfolding n k σ (r • L x) =
      r * (r ^ 2 * L x 0 ^ 3 + σ * L x 0 + r * U) := fun σ r => by
    have : (∑ i : Fin n, if (i : ℕ) < k then -(r • L x) i.succ ^ 2 else (r • L x) i.succ ^ 2) =
        r ^ 2 * U := by
      rw [hU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [Published2.BirthDeath.unfolding, this, PiLp.smul_apply, smul_eq_mul]
    ring
  have key' : ∀ τ a : ℝ, 1 ≤ a → (a * t) ^ 2 * (x 0 ^ 3 / 3) + τ * x 0 + a * t * transForm s x =
      (a * t) ^ 2 * L x 0 ^ 3 + c * τ * L x 0 + a * t * U := fun τ a ha => by
    have := key τ a ha
    rw [hc, hu] at this
    exact mul_left_cancel₀ (by positivity) this
  have h1 := key' 0 1 le_rfl
  have h2 := key' 0 2 one_le_two
  have h3 := key' 1 1 le_rfl
  have e1 : x 0 ^ 3 / 3 = L x 0 ^ 3 := mul_left_cancel₀ (pow_ne_zero 2 ht.ne') (by linarith)
  have e2 : transForm s x = U := mul_left_cancel₀ ht.ne' (by linarith)
  rw [cubic, Published2.BirthDeath.unfolding, ← hU, e1, e2]
  linear_combination τ * (h3 - h1)

/-- **The family in three variables.**  There are an index `k ≤ 2`, a positive number `c` and an
invertible linear map `L` of `ℝ³` such that the value of `Canon.BirthModel.height s s' m` at `p` is
that of the member `c * coeff m p` of the standard family of index `k` at `L p`, for all `m` and
`p`, exactly when `s` and `s'` are not zero. -/
theorem exists_height_eq_unfolding_iff_three (s s' : ℝ) :
    (∃ k ≤ 2, ∃ c > 0, ∃ L : Canon.BirthModel.Space ≃ₗ[ℝ] Canon.BirthModel.Space, ∀ m p,
      Canon.BirthModel.height s s' m p =
        Published2.BirthDeath.unfolding 2 k (c * Canon.BirthModel.coeff m p) (L p)) ↔
      s ≠ 0 ∧ s' ≠ 0 := by
  have h : ∀ m p, Canon.BirthModel.height s s' m p = height ![s, s'] m p := fun m p =>
    congrArg (p 0 ^ 3 / 3 + coeff m p * p 0 + ·)
      (Fin.sum_univ_two fun i => ![s, s'] i * p i.succ ^ 2).symm
  simp only [h]
  exact (exists_height_eq_unfolding_iff ![s, s']).trans (by simp [Fin.forall_fin_two])

end Published2.Links.BirthDeath
