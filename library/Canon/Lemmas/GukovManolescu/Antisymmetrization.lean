/-
The coefficients of an antisymmetrized series, by cases.
-/
import Canon.GukovManolescu.Expansion

/-!
# The coefficients of `½ ∑ f_m (x^{m/2} - x^{-m/2})`

* `GukovManolescu.antisymmetrization_eq_ite`: `f_k / 2`, `-f_{-k} / 2` or `0`.
* `GukovManolescu.antisymmetrization_eq_iff`: the series determines the `f_m` with `m` odd and
  positive, and depends on nothing else.
* `GukovManolescu.range_antisymmetrization`: these are all the antisymmetric series in odd powers of
  `x^{1/2}`.

Lemma-level file: no notion of the library is defined here.
-/

namespace GukovManolescu

/-- The coefficient at `x^{k/2}` is `f_k / 2` for odd `k > 0`, `-f_{-k} / 2` for odd `k < 0` and
`0` for even `k`. -/
theorem antisymmetrization_eq_ite (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    antisymmetrization f k =
      if Odd k then if 0 < k then (1 / 2 : ℚ) • f k else -((1 / 2 : ℚ) • f (-k)) else 0 := by
  unfold antisymmetrization
  by_cases hk : Odd k
  · by_cases h0 : 0 < k
    · simp [hk, h0, h0.le]
    · have h0' : k < 0 := lt_of_le_of_ne (not_lt.1 h0) (by rintro rfl; simp at hk)
      simp [hk, h0, h0']
  · simp [hk]

/-- The series `½ ∑ f_m (x^{m/2} - x^{-m/2})` determines the coefficients `f_m` with `m` odd and
positive, and it depends on no other value of `f`. -/
theorem antisymmetrization_eq_iff {f g : ℤ → HahnSeries ℚ ℚ} :
    antisymmetrization f = antisymmetrization g ↔ ∀ m, Odd m → 0 < m → f m = g m := by
  refine ⟨fun h m hm hpos => ?_, fun h => funext fun k => ?_⟩
  · have := congrFun h m
    rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite, if_pos hm, if_pos hpos, if_pos hm,
      if_pos hpos] at this
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℚ) ≠ 0) this
  · rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite]
    split_ifs with hk h0
    · rw [h k hk h0]
    · have : k ≠ 0 := by rintro rfl; simp at hk
      rw [h (-k) hk.neg (by omega)]
    · rfl

/-- **Every series in odd powers of `x^{1/2}` that changes sign under `x ↦ x⁻¹` is
`½ ∑ f_m (x^{m/2} - x^{-m/2})`**, the sum over the odd positive `m`. -/
theorem range_antisymmetrization :
    Set.range antisymmetrization =
      {φ | (∀ k, φ (-k) = -φ k) ∧ ∀ k, ¬ Odd k → φ k = 0} := by
  refine Set.Subset.antisymm ?_ fun φ ⟨hneg, heven⟩ => ⟨fun m => (2 : ℚ) • φ m, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨fun k => ?_, fun k hk => by rw [antisymmetrization_eq_ite, if_neg hk]⟩
    by_cases hk : Odd k
    · have h0 : k ≠ 0 := by rintro rfl; simp at hk
      rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite, if_pos hk.neg, if_pos hk]
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [if_pos (by omega), if_neg (by omega), neg_neg]
      · rw [if_neg (by omega), if_pos h, neg_neg]
    · rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite, if_neg hk,
        if_neg (by simpa using hk), neg_zero]
  · funext k
    rw [antisymmetrization_eq_ite]
    split_ifs with h h'
    · rw [smul_smul]; norm_num
    · rw [hneg, smul_neg, smul_neg, neg_neg, smul_smul]; norm_num
    · exact (heven k h).symm

end GukovManolescu
