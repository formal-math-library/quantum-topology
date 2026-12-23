/-
The sums that give the index of the figure-eight knot along its short loop.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIndex

/-!
# The summands of the index of the figure-eight knot

`figureEightTerm k e` is the product of tetrahedron indices with edge weight `k` at the `e`-th
multiple of the loop of two steps in the two-tetrahedron triangulation of the figure-eight knot.
Its degree grows with `|k| + |e|`, so its first coefficients come from finitely many pairs.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex.FigureEight

/-- The summand with weight `k` of the index at `e`. -/
def summand (k e : ℤ) : LaurentSeries ℤ :=
  negVarPow (2 * k) * (symmetricIndex k (-e) (2 * k) * symmetricIndex (2 * k + e) k 0)

/-- The lowest exponent of the summand with weight `k` of the index at `e`. -/
def degree (k e : ℤ) : ℤ :=
  2 * k + (lowestExponent k (-e) (2 * k) + lowestExponent (2 * k + e) k 0)

theorem le_degree (k e : ℤ) : |k| + |e| - 1 ≤ degree k e := by
  simp only [degree, lowestExponent, abs_eq_max_neg]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem coeff_summand_eq_zero {k e d : ℤ} (h : d < degree k e) : (summand k e).coeff d = 0 := by
  rw [summand, negVarPow, coeff_single_mul]
  refine mul_eq_zero_of_right _ (coeff_mul_eq_zero (fun _ => coeff_symmetricIndex_eq_zero)
    (fun _ => coeff_symmetricIndex_eq_zero) ?_)
  simp only [degree] at h
  omega

theorem coeff_summand_degree {k e d : ℤ} (h : d = degree k e) :
    (summand k e).coeff d =
      ((min k (min (-e) (2 * k))).negOnePow : ℤ) *
        ((min (2 * k + e) (min k 0)).negOnePow : ℤ) := by
  subst h
  rw [summand, negVarPow, coeff_single_mul, Int.negOnePow_two_mul, Units.val_one, one_mul,
    show degree k e - 2 * k = lowestExponent k (-e) (2 * k) + lowestExponent (2 * k + e) k 0 + (0 : ℕ) by
      simp [degree],
    coeff_mul_add (fun _ => coeff_symmetricIndex_eq_zero) (fun _ => coeff_symmetricIndex_eq_zero)]
  simp [coeff_symmetricIndex_lowestExponent]

theorem degree_pos {k e : ℤ} (h : k ≠ 0 ∨ e ≠ 0) : 2 ≤ degree k e := by
  by_cases hs : 3 ≤ |k| + |e|
  · have := le_degree k e; omega
  · have hk := abs_le.1 (show |k| ≤ 2 by have := abs_nonneg e; omega)
    have he := abs_le.1 (show |e| ≤ 2 by have := abs_nonneg k; omega)
    obtain ⟨hk₁, hk₂⟩ := hk
    obtain ⟨he₁, he₂⟩ := he
    interval_cases k <;> interval_cases e <;> first | decide | simp at h

/-- The six pairs `(k, e)` besides the origin whose summand starts at `q`, with coefficient
`-1` each; every other summand starts later. -/
theorem degree_two (k e : ℤ) :
    (k, e) ∈ ({(-1, 1), (-1, 2), (0, -1), (0, 1), (1, -2), (1, -1)} : Finset (ℤ × ℤ)) ∨
      (k = 0 ∧ e = 0) ∨ 2 < degree k e := by
  by_cases hs : 4 ≤ |k| + |e|
  · have := le_degree k e; omega
  · have hk := abs_le.1 (show |k| ≤ 3 by have := abs_nonneg e; omega)
    have he := abs_le.1 (show |e| ≤ 3 by have := abs_nonneg k; omega)
    obtain ⟨hk₁, hk₂⟩ := hk
    obtain ⟨he₁, he₂⟩ := he
    interval_cases k <;> interval_cases e <;> decide

theorem coeff_summand_origin : (summand 0 0).coeff 0 = 1 ∧ (summand 0 0).coeff 2 = -2 := by
  have hJ := coeff_symmetricIndex_zero_low
  have hl : ∀ x < (0 : ℤ), (symmetricIndex 0 0 0).coeff x = 0 := fun x hx =>
    coeff_symmetricIndex_eq_zero (by simpa [lowestExponent] using hx)
  have hs : ∀ d : ℕ, (summand 0 0).coeff d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (symmetricIndex 0 0 0).coeff (0 + p.1) * (symmetricIndex 0 0 0).coeff (0 + p.2) := by
    intro d
    rw [← coeff_mul_add hl hl d]
    simp [summand, negVarPow]
  refine ⟨by simpa [hJ.1] using hs 0, ?_⟩
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, hs]
  simp [Finset.Nat.antidiagonal_succ, hJ.1, hJ.2.1, hJ.2.2]

/-- The constant coefficient of the index at `e`. -/
theorem finsum_coeff_zero (e : ℤ) :
    ∑ᶠ k, (summand k e).coeff 0 = if e = 0 then 1 else 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [finsum_eq_single _ 0 fun k hk => coeff_summand_eq_zero (by
      have := degree_pos (e := 0) (Or.inl hk); omega), if_pos rfl]
    exact coeff_summand_origin.1
  · rw [if_neg he]
    exact finsum_eq_zero_of_forall_eq_zero fun k => coeff_summand_eq_zero (by
      have := degree_pos (k := k) (Or.inr he); omega)

/-- The coefficient of `q` in the index at `e`: `-2, -2, -2, -1, -1` for `e = 0, ±1, ±2`. -/
theorem finsum_coeff_two (e : ℤ) :
    ∑ᶠ k, (summand k e).coeff 2 =
      if |e| ≤ 1 then -2 else if |e| = 2 then -1 else 0 := by
  have h0 : ∀ k, k ∉ ({-1, 0, 1} : Finset ℤ) → (summand k e).coeff 2 = 0 := fun k hk =>
    coeff_summand_eq_zero (by
      rcases degree_two k e with h | ⟨rfl, -⟩ | h
      · simp at h; simp at hk; omega
      · simp at hk
      · exact h)
  rw [finsum_eq_sum_of_support_subset _ (s := ({-1, 0, 1} : Finset ℤ))
    fun k hk => by_contra fun h => hk (h0 k h)]
  by_cases he : 3 ≤ |e|
  · rw [if_neg (by omega), if_neg (by omega)]
    refine sum_eq_zero fun k _ => coeff_summand_eq_zero ?_
    rcases degree_two k e with h | ⟨-, rfl⟩ | h
    · simp at h; rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at he
    · simp at he
    · exact h
  · have he' := abs_le.1 (show |e| ≤ 2 by omega)
    obtain ⟨he₁, he₂⟩ := he'
    have v : ∀ k e : ℤ, (k, e) ≠ (0, 0) → (summand k e).coeff 2 =
        if degree k e = 2 then ((min k (min (-e) (2 * k))).negOnePow : ℤ) *
          ((min (2 * k + e) (min k 0)).negOnePow : ℤ) else 0 := by
      intro k e hne
      split_ifs with h
      · exact coeff_summand_degree h.symm
      · refine coeff_summand_eq_zero (lt_of_le_of_ne ?_ (Ne.symm h))
        exact degree_pos (by by_contra h'; rw [not_or, not_not, not_not] at h'; exact hne (by rw [h'.1, h'.2]))
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    interval_cases e
    case _ => rw [v _ _ (by decide), v _ _ (by decide), v _ _ (by decide)]; decide
    case _ => rw [v _ _ (by decide), v _ _ (by decide), v _ _ (by decide)]; decide
    case _ => rw [v _ _ (by decide), coeff_summand_origin.2, v _ _ (by decide)]; decide
    case _ => rw [v _ _ (by decide), v _ _ (by decide), v _ _ (by decide)]; decide
    case _ => rw [v _ _ (by decide), v _ _ (by decide), v _ _ (by decide)]; decide

end ThreeDIndex.FigureEight

end
