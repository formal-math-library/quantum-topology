/-
The operators of all slopes in the form of Neguț.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagExponents
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagRows
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagShifts
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagTableaux

/-!
# The formula for the operators of all slopes

The matrix coefficients of the flags of ideals are those of the operators that add boxes one after
the other.  For a vector `(k n, k m)` with `n` and `m` coprime the exponents of the slope `m / n`
are repeated `k` times, with shifts at the places between the copies.

## Main results

* `FurtherNotions.HilbertAction.prod_zpow_shiftedExponents`: the shifts as factors.
* `FurtherNotions.HilbertAction.mul_flagCoefficient`: the matrix coefficients.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset

/-- The exponents of a vector `(n, m)`, repeated, are those of its multiples. -/
theorem getD_slopeExponents {n : ℕ} (hn : 0 < n) (m : ℤ) {k : ℕ} (hk : 0 < k) (p : ℕ) :
    (slopeExponents n m).getD (p % n) 0 =
      ((p + 1 : ℕ) : ℤ) * (k * m) / ((k * n : ℕ) : ℤ) -
        (((p + 1 : ℕ) : ℤ) - 1) * (k * m) / ((k * n : ℕ) : ℤ) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (i : ℤ) : i * (k * m) / ((k * n : ℕ) : ℤ) = i * m / n := by
    rw [Nat.cast_mul, mul_left_comm, Int.mul_ediv_mul_of_pos _ _ hk']
  have h2 : (p : ℤ) = (p % n : ℕ) + n * (p / n : ℕ) := by exact_mod_cast (Nat.mod_add_div p n).symm
  have h3 (i : ℤ) : (i + n * (p / n : ℕ)) * m / n = i * m / n + (p / n : ℕ) * m := by
    rw [← Int.add_mul_ediv_left _ _ hn']
    ring_nf
  rw [h1, h1, Nat.cast_succ, add_sub_cancel_right, h2, add_right_comm, h3, h3,
    add_sub_add_right_eq_sub, slopeExponents, List.getD_eq_getElem _ _ (by
      simpa using Nat.mod_lt p hn)]
  simp

variable {K : Type*} [Field K]

/-- The shifts of the exponents as factors. -/
theorem prod_zpow_shiftedExponents {χ : ℕ → K} {l : List ℤ} (hl : l ≠ []) {k j : ℕ} (hj : j < k)
    (hχ : ∀ i ∈ Icc 1 (k * l.length), χ i ≠ 0) :
    ∏ i ∈ Icc 1 (k * l.length), χ i ^ ((shiftedExponents l k j).getD (i - 1) 0 - 1) =
      (∏ r ∈ Icc 1 j, χ (l.length * (k - r) + 1) / χ (l.length * (k - r))) *
        ∏ i ∈ Icc 1 (k * l.length), χ i ^ (l.getD ((i - 1) % l.length) 0 - 1) := by
  have hn := List.length_pos_iff.2 hl
  have h1 : ∀ i ∈ Icc 1 (k * l.length), χ i ^ ((shiftedExponents l k j).getD (i - 1) 0 - 1) =
      χ i ^ (l.getD ((i - 1) % l.length) 0 - 1) *
        ((if l.length ∣ i - 1 ∧ (k - j) * l.length ≤ i - 1 then χ i else 1) /
          if l.length ∣ i ∧ (k - j) * l.length ≤ i ∧ i < k * l.length then χ i else 1) :=
    fun i hi => by
      have h2 := hχ i hi
      obtain ⟨h3, h4⟩ := mem_Icc.1 hi
      rw [shiftedExponents, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
        List.getElem_range, Nat.sub_add_cancel h3]
      generalize l.getD ((i - 1) % l.length) 0 = a
      split_ifs
      · rw [add_sub_cancel_right, div_self h2, mul_one]
      · rw [sub_zero, div_one, add_sub_right_comm, zpow_add_one₀ h2]
      · rw [add_zero, sub_right_comm, zpow_sub_one₀ h2, one_div]
      · rw [add_zero, sub_zero, div_one, mul_one]
  rw [prod_congr rfl h1, prod_mul_distrib, prod_div_distrib, mul_comm, prod_div_distrib]
  generalize l.length = n at hn
  have hinj : Set.InjOn (fun r => n * (k - r)) (Icc 1 j : Finset ℕ) := fun r hr s hs e => by
    have h2 := (mem_Icc.1 hr).2
    have h3 := (mem_Icc.1 hs).2
    have h4 := Nat.eq_of_mul_eq_mul_left hn e
    omega
  have hle : ∀ r ∈ Icc 1 j, (k - j) * n ≤ n * (k - r) ∧ n * (k - r) + n ≤ k * n := fun r hr => by
    obtain ⟨h2, h3⟩ := mem_Icc.1 hr
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (h3.trans hj.le)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [Nat.add_sub_cancel_left, mul_comm n]
    exact ⟨Nat.mul_le_mul_right n (by omega), by nlinarith⟩
  have hsurj : ∀ i, n ∣ i → (k - j) * n ≤ i → i < k * n → ∃ r ∈ Icc 1 j, n * (k - r) = i := by
    rintro _ ⟨s, rfl⟩ h2 h3
    rw [mul_comm n] at h2 h3
    have h4 := Nat.le_of_mul_le_mul_right h2 hn
    have h5 := Nat.lt_of_mul_lt_mul_right h3
    exact ⟨k - s, mem_Icc.2 (by omega), by rw [Nat.sub_sub_self h5.le]⟩
  congr 2
  · rw [← prod_filter]
    refine (prod_nbij (fun r => n * (k - r) + 1) (fun r hr => ?_) (fun r hr s hs e =>
      hinj hr hs (Nat.succ_injective e)) (fun i hi => ?_) fun r _ => rfl).symm
    · have h2 := hle r hr
      rw [mem_filter, mem_Icc, Nat.add_sub_cancel]
      exact ⟨by omega, dvd_mul_right _ _, h2.1⟩
    · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hi
      rw [mem_Icc] at h2
      obtain ⟨r, hr, e⟩ := hsurj (i - 1) h3 h4 (by omega)
      exact ⟨r, hr, by dsimp only; omega⟩
  · rw [← prod_filter]
    refine (prod_nbij (fun r => n * (k - r)) (fun r hr => ?_) hinj (fun i hi => ?_)
      fun r _ => rfl).symm
    · have h2 := hle r hr
      have h3 : 0 < k - j := by omega
      have h4 := Nat.mul_pos h3 hn
      rw [mem_filter, mem_Icc]
      exact ⟨by omega, dvd_mul_right _ _, h2.1, by omega⟩
    · obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 hi
      exact hsurj i h3 h4 h5

/-- The weights of the boxes of a tableau are not zero. -/
theorem weight_ne_zero {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) {ν μ : YoungDiagram} {N : ℕ}
    (e : SkewTableau ν μ N) (i : ℕ) : e.weight q t i ≠ 0 := by
  rw [SkewTableau.weight]
  split_ifs
  · exact mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)
  · exact one_ne_zero

/-- **The matrix coefficients of the source** in terms of the operators that add boxes. -/
theorem mul_flagCoefficient [CharZero K] {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t]) {n : ℕ}
    (hn : 0 < n) {m : ℤ} (hg : Int.gcd n m = 1) {k : ℕ} (hk : 0 < k) (ν μ : YoungDiagram) :
    (-t) ^ (k * n) / ((q - 1) * (1 - t)) *
        flagCoefficient q t (k * n) (k * m - (k * n : ℕ)) ν μ =
      (-((1 - q) * (1 - t))) ^ (k * n) / -((1 - q ^ k) * (1 - t ^ k)) * ∑ j ∈ range k,
        (q * t) ^ j * chainOperator q t (shiftedExponents (slopeExponents n m) k j)
          (Finsupp.single ν 1) μ := by
  classical
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hD (S : List ℤ) (N : ℕ) (hS : S ≠ []) (hN : S.length = N) :
      chainOperator q t S (Finsupp.single ν 1) μ = if ν ≤ μ then
        (q * (q * t - 1))⁻¹ ^ N * (tangentClass q t ν / tangentClass q t μ) *
          ∑ e : SkewTableau ν μ N, let χ := e.weight q t
            (∏ i ∈ Icc 1 N, χ i ^ (S.getD (i - 1) 0 - 1) * (q * t * χ i - 1)) /
              (∏ i ∈ Ico 1 N, (1 - q * t * (χ (i + 1) / χ i))) *
              (∏ i ∈ Icc 1 N, ∏ j ∈ Ioc i N, (shuffleFactor q t (χ j / χ i))⁻¹) *
              ∏ i ∈ Icc 1 N, ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / χ i))⁻¹
        else 0 := by
    subst hN
    exact chainOperator_single_apply_eq_sum hqt hS ν μ
  have hl : slopeExponents n m ≠ [] := fun e => hn.ne' (by
    rw [← length_slopeExponents n m, e, List.length_nil])
  have h1 : Int.gcd ((k * n : ℕ) : ℤ) (k * m - (k * n : ℕ)) = k := by
    rw [Int.gcd_sub_self_right, Nat.cast_mul, Int.gcd_mul_left, hg, mul_one, Int.natAbs_natCast]
  have h2 (j : ℕ) : (shiftedExponents (slopeExponents n m) k j).length = k * n := by
    simp [shiftedExponents]
  simp only [fun j => hD _ _ (shiftedExponents_ne_nil hl hk j) (h2 j), flagCoefficient, h1,
    Nat.mul_div_cancel_left n hk]
  split_ifs with h
  · have hc : (-t) ^ (k * n) / ((q - 1) * (1 - t)) * (((q - 1) * (t - 1) /
        (q * t * (q * t - 1))) ^ (k * n) / ((q ^ k - 1) * (t ^ k - 1) / ((q - 1) * (t - 1)))) =
        (-((1 - q) * (1 - t))) ^ (k * n) / -((1 - q ^ k) * (1 - t ^ k)) *
          (q * (q * t - 1))⁻¹ ^ (k * n) := by
      have h4 : -t * ((q - 1) * (t - 1) / (q * t * (q * t - 1))) =
          -((1 - q) * (1 - t)) * (q * (q * t - 1))⁻¹ := by
        field_simp
        ring
      rw [mul_comm (_ / _) (_ ^ (k * n) / _), div_mul_div_comm, mul_comm (_ ^ (k * n)), ← mul_pow,
        h4, mul_pow, mul_div_right_comm]
      have h5 : q - 1 ≠ 0 := sub_ne_zero.2 (by
        simpa using pow_mul_inv_pow_ne_one hqt 1 0 (Or.inl one_ne_zero))
      have h6 : t - 1 ≠ 0 := sub_ne_zero.2 fun e =>
        pow_mul_inv_pow_ne_one hqt 0 1 (Or.inr one_ne_zero) (by simp [e])
      congr 2
      field_simp
      ring
    rw [← mul_assoc, ← mul_assoc, hc]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have h4 := fun j (hj : j ∈ range k) => prod_zpow_shiftedExponents hl (mem_range.1 hj)
      fun i _ => weight_ne_zero hq0 ht0 e i
    have h6 (i : ℤ) : i * (k * m - (k * n : ℕ)) / ((k * n : ℕ) : ℤ) =
        i * (k * m) / ((k * n : ℕ) : ℤ) - i := by
      rw [mul_sub, Int.sub_mul_ediv_right _ _ (Nat.cast_ne_zero.2 (Nat.mul_pos hk hn).ne')]
    have h5 : ∀ i ∈ Icc 1 (k * n), e.weight q t i ^ ((i : ℤ) * (k * m - (k * n : ℕ)) /
        ((k * n : ℕ) : ℤ) - (i - 1) * (k * m - (k * n : ℕ)) / ((k * n : ℕ) : ℤ)) *
          (q * t * e.weight q t i - 1) =
          e.weight q t i ^ ((slopeExponents n m).getD ((i - 1) % n) 0 - 1) *
            (q * t * e.weight q t i - 1) := fun i hi => by
      rw [getD_slopeExponents hn m hk, Nat.sub_add_cancel (mem_Icc.1 hi).1, h6, h6,
        sub_sub_sub_comm, sub_sub_cancel]
    simp only [length_slopeExponents] at h4
    rw [prod_congr rfl h5]
    simp only [prod_mul_distrib]
    rw [sum_mul, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [h4 j hj]
    ring
  · simp

end FurtherNotions.HilbertAction

end
