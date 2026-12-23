import Canon.Lemmas.Cluster.PathOrdered
import Canon.Published3.Cluster.ElementaryAutomorphism

/-!
# The lowest coefficients of a composite of elementary automorphisms

The elementary automorphism of `n` has only terms at the multiples of `n`. So a coefficient at `ν`
of a composite does not change when an elementary automorphism of some `n` with `¬ n ≤ ν` is added,
and it changes by one term if `n ≤ ν` but `¬ 2 n ≤ ν`.

## Main results

* `Published3.Cluster.coeff_crossingComp_elementary_of_not_le`: the first case.
* `Published3.Cluster.coeff_crossingComp_elementary_of_le`: the second case.
-/

namespace Published3.Cluster

open _root_.Cluster Finset

variable {ι R k : Type*} [Fintype ι] {ex : Finset ι} [CommRing R] [BinomialRing R] [CommRing k]
  [Algebra R k]

/-- The coefficient of an elementary automorphism at `n`. -/
theorem coeff_elementaryAutomorphism_self {n : ex →₀ ℕ} (hn : n ≠ 0) (c : R) (m : ι → ℤ) :
    MvPowerSeries.coeff n (elementaryAutomorphism k n c m) =
      algebraMap R k (c * wallHeight n m) := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hn
  rw [elementaryAutomorphism, if_neg hn, PowerSeries.coeff_subst (.monomial hn 1),
    finsum_eq_single _ 1]
  · rw [pow_one, MvPowerSeries.coeff_monomial_same, PowerSeries.binomialSeries_coeff,
      Ring.choose_one_right, Algebra.algebraMap_eq_smul_one]
    simp
  · intro i hi
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
    intro h
    have h1 := DFunLike.congr_fun h a
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    exact hi (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha) (by rw [← h1, one_mul]))

/-- The constant coefficient of an elementary automorphism. -/
theorem coeff_zero_elementaryAutomorphism (n : ex →₀ ℕ) (c : R) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (elementaryAutomorphism k n c m) = 1 := by
  classical
  rw [elementaryAutomorphism]
  split_ifs with hn
  · exact MvPowerSeries.coeff_zero_one
  · rw [PowerSeries.coeff_subst (.monomial hn 1), finsum_eq_single _ 0]
    · simp
    · intro i hi
      rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
      exact fun h => (smul_ne_zero hi hn) h.symm

/-- An elementary automorphism has only terms at the multiples of `n`. -/
theorem coeff_elementaryAutomorphism_eq_zero {n ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • n) (c : R)
    (m : ι → ℤ) : MvPowerSeries.coeff ν (elementaryAutomorphism k n c m) = 0 := by
  classical
  by_cases hn : n = 0
  · rw [elementaryAutomorphism, if_pos hn, MvPowerSeries.coeff_one, if_neg fun h => hν 0 (by simpa)]
  · rw [elementaryAutomorphism, if_neg hn, PowerSeries.coeff_subst (.monomial hn 1),
      finsum_eq_zero_of_forall_eq_zero]
    intro i
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg (hν i), smul_zero]

variable [DecidableEq ι] {B : Matrix ι ex ℤ}

/-- A composite with the elementary automorphism of `n` has the same coefficient at `ν`, unless
`n ≤ ν`. -/
theorem coeff_crossingComp_elementary_of_not_le (Θ : (ι → ℤ) → MvPowerSeries ex k) {n ν : ex →₀ ℕ}
    (hν : ¬ n ≤ ν) (c : R) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (crossingComp B (elementaryAutomorphism k n c) Θ m) =
      MvPowerSeries.coeff ν (Θ m) := by
  classical
  rw [coeff_crossingComp, sum_eq_single (ν, 0)]
  · rw [coeff_zero_elementaryAutomorphism, mul_one]
  · rintro ⟨p, q⟩ hpq hne
    rw [mem_antidiagonal] at hpq
    rw [coeff_elementaryAutomorphism_eq_zero, mul_zero]
    rintro (_ | j) hj
    · simp only [zero_smul] at hj
      exact hne (by rw [← hpq, hj, add_zero])
    · refine hν ?_
      rw [← hpq, hj, succ_nsmul]
      exact le_add_left (le_add_left le_rfl)
  · exact fun h => (h (mem_antidiagonal.2 (add_zero ν))).elim

/-- A composite with the elementary automorphism of `n` has one more term in its coefficient at
`ν`, if `n ≤ ν` but not `2 n ≤ ν`. -/
theorem coeff_crossingComp_elementary_of_le (Θ : (ι → ℤ) → MvPowerSeries ex k) {n ν ν' : ex →₀ ℕ}
    (hν : ν' + n = ν) (hν' : ¬ n ≤ ν') (c : R) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (crossingComp B (elementaryAutomorphism k n c) Θ m) =
      MvPowerSeries.coeff ν (Θ m) + MvPowerSeries.coeff ν' (Θ m) *
        algebraMap R k (c * wallHeight n (m + wallExponent B ν')) := by
  classical
  have hn : n ≠ 0 := fun h => hν' (h ▸ bot_le)
  have hmem : (ν, (0 : ex →₀ ℕ)) ∈ antidiagonal ν := mem_antidiagonal.2 (add_zero ν)
  rw [coeff_crossingComp, ← add_sum_erase _ _ hmem, coeff_zero_elementaryAutomorphism, mul_one,
    sum_eq_single (ν', n)]
  · rw [coeff_elementaryAutomorphism_self hn]
  · rintro ⟨p, q⟩ hpq hne
    rw [mem_erase, mem_antidiagonal] at hpq
    rw [coeff_elementaryAutomorphism_eq_zero, mul_zero]
    rintro (_ | _ | j) hj
    · simp only [zero_smul] at hj
      exact hpq.1 (by rw [← hpq.2, hj, add_zero])
    · simp only [zero_add, one_smul] at hj
      refine hne (Prod.ext ?_ hj)
      have h := hpq.2
      simp only [hj, ← hν] at h
      exact add_right_cancel h
    · refine hν' ?_
      have h : p + (j + 1) • n + n = ν' + n := by
        rw [hν, ← hpq.2, hj, add_assoc, ← succ_nsmul]
      rw [← add_right_cancel h, succ_nsmul]
      exact le_add_left (le_add_left le_rfl)
  · intro h
    refine (h (mem_erase.2 ⟨fun h => hn (congrArg Prod.snd h), mem_antidiagonal.2 hν⟩)).elim

end Published3.Cluster
