import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Uniqueness of Duflo functions

The class in `tr_2` of `a(x) + a(y) - a(ch(x, y))`, for a power series `a` in one variable,
determines `a` up to its terms of degree at most one (`KV.coeff_eq_zero_of_mk_duflo_eq_zero`):
the map `δ̃` of Alekseev and Torossian is injective on the series without terms of degree `0`
and `1`. The proof reads off the coefficient of `s ^ k` from the cyclic rotations of the word
`x ^ (k - 1) y`, by induction on `k`.
-/

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- In the `k`-th power of a series without constant term, the coefficient of a word of length
`k` is the product of the coefficients of its letters in the series. -/
theorem Ass.coeff_pow_length {X : Type*} {f : Ass K X} (hf : coeff [] f = 0) (v : List X) :
    coeff v (f ^ v.length) = (v.map fun x => coeff [x] f).prod := by
  induction v with
  | nil => simp [coeff_one]
  | cons x v ih =>
    rw [List.length_cons, pow_succ', coeff_mul, Finset.sum_eq_single 1]
    · simp [ih]
    · intro i hi hi1
      rcases Nat.lt_or_ge i 1 with h0 | h2
      · have : i = 0 := by omega
        subst this
        simp [hf]
      · have hlen : ((x :: v).drop i).length < v.length := by
          simp only [List.length_drop, List.length_cons]
          have := Finset.mem_range.mp hi
          simp only [List.length_cons] at this
          omega
        rw [mem_degreeGE_iff_coeff.mp (pow_mem_degreeGE hf v.length) _ hlen, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by simp)) h

/-- Duflo functions are unique up to their terms of degree at most one: if the class of
`a(x) + a(y) - a(ch(x, y))` vanishes in `tr_2`, the power series `a` has no term of degree
`k ≥ 2`. The cyclic rotations of the word `x ^ (k - 1) y` have the coefficient `1` in
`ch(x, y) ^ k`, and do not occur in `a(x)` and `a(y)`. -/
theorem coeff_eq_zero_of_mk_duflo_eq_zero [CharZero K] {a : PowerSeries K}
    (h : tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) = 0) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff k a = 0 := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hc0 : coeff [] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 0 := coeff_nil_ch _ _
  have hc1 : ∀ z : Fin 2, coeff [z] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 := by
    intro z
    rw [coeff_ch_of_length_lt_three hx hy (by simp)]
    fin_cases z <;> simp [coeff_gen, coeff_gen_mul]
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h
  -- the rotation sums of the Campbell–Hausdorff series vanish on words of length at least two
  have hch : ∀ w : List (Fin 2), 2 ≤ w.length →
      ∑ i ∈ Finset.range w.length, coeff (w.rotate i) (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 0 := by
    intro w hw
    have h1 : tr.mk (ch (gen 0) (gen 1) - (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
      rw [map_sub, tr.mk_ch (gen_mem_lie 0) (gen_mem_lie 1), sub_self]
    rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h1
    have h2 := h1 w (by rintro rfl; simp at hw)
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl : (w.rotate i).length ≠ 1 := by rw [List.length_rotate]; omega
    have e0 : coeff (w.rotate i) (gen 0 : Ass K (Fin 2)) = 0 := by
      rw [coeff_gen, if_neg]
      intro e
      exact hl (by rw [e]; rfl)
    have e1 : coeff (w.rotate i) (gen 1 : Ass K (Fin 2)) = 0 := by
      rw [coeff_gen, if_neg]
      intro e
      exact hl (by rw [e]; rfl)
    rw [map_sub, map_add, e0, e1, add_zero, sub_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    set w : List (Fin 2) := List.replicate m 0 ++ [1] with hw
    have hwl : w.length = m + 1 := by simp [hw]
    have hmem0 : ∀ i, (0 : Fin 2) ∈ w.rotate i := fun i => by
      rw [List.mem_rotate, hw]
      exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hmem1 : ∀ i, (1 : Fin 2) ∈ w.rotate i := fun i => by
      rw [List.mem_rotate, hw]
      simp
    have key : ∀ i, coeff (w.rotate i) (evalSeries a (gen 0) + evalSeries a (gen 1) -
        evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) =
        -(PowerSeries.coeff 1 a * coeff (w.rotate i) (ch (gen 0) (gen 1) : Ass K (Fin 2))) -
          PowerSeries.coeff (m + 1) a := by
      intro i
      have hl : (w.rotate i).length = m + 1 := by rw [List.length_rotate, hwl]
      have e0 : coeff (w.rotate i) (evalSeries a (gen 0) : Ass K (Fin 2)) = 0 := by
        rw [coeff_evalSeries]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_gen_pow, if_neg, mul_zero]
        intro e
        have := hmem1 i
        rw [e, List.mem_replicate] at this
        exact absurd this.2 (by decide)
      have e1 : coeff (w.rotate i) (evalSeries a (gen 1) : Ass K (Fin 2)) = 0 := by
        rw [coeff_evalSeries]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_gen_pow, if_neg, mul_zero]
        intro e
        have := hmem0 i
        rw [e, List.mem_replicate] at this
        exact absurd this.2 (by decide)
      have e2 : coeff (w.rotate i) (evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) =
          PowerSeries.coeff 1 a * coeff (w.rotate i) (ch (gen 0) (gen 1) : Ass K (Fin 2)) +
            PowerSeries.coeff (m + 1) a := by
        rw [coeff_evalSeries, hl, Finset.sum_range_succ]
        have hlast : coeff (w.rotate i) ((ch (gen 0) (gen 1) : Ass K (Fin 2)) ^ (m + 1)) = 1 := by
          have := Ass.coeff_pow_length hc0 (w.rotate i)
          rw [hl] at this
          rw [this]
          apply List.prod_eq_one
          intro c hc
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hc
          exact hc1 z
        rw [hlast, mul_one]
        congr 1
        rw [Finset.sum_eq_single 1]
        · rw [pow_one]
        · intro j hj hj1
          rcases Nat.lt_or_ge j 1 with h0 | h2
          · have : j = 0 := by omega
            subst this
            rw [pow_zero, coeff_one, if_neg, mul_zero]
            intro e
            have := hmem0 i
            rw [e] at this
            simp at this
          · rw [ih j (by have := Finset.mem_range.mp hj; omega) (by omega), zero_mul]
        · intro hn
          exact absurd (Finset.mem_range.mpr (by omega)) hn
      rw [map_sub, map_add, e0, e1, e2]
      ring
    have hsum := h w (by rw [hw]; simp)
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hch w (by omega), mul_zero, neg_zero, zero_sub, Finset.sum_const,
      Finset.card_range, hwl, nsmul_eq_mul, neg_eq_zero] at hsum
    rcases mul_eq_zero.mp hsum with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.mpr (by omega))
    · exact h0

end KV
