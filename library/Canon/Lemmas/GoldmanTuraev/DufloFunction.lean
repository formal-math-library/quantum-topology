/-
The power series in the second equation of the Kashiwara-Vergne problem is determined up to its
linear term.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.GoldmanTuraev.Centre.Center

/-!
# Duflo functions

In at least two letters the cyclic series `|h(x₁) + ⋯ + h(xₙ) - h(x₁ + ⋯ + xₙ)|` determines all
coefficients of `h` but that of the linear term, which cancels.

## Main results

* `GoldmanTuraev.dufloSeries_eq_iff`: the series with the same value.
-/

open Finset KV

noncomputable section

namespace GoldmanTuraev

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- **The Duflo function is unique up to its linear term.** -/
theorem dufloSeries_eq_iff (hn : 2 ≤ n) {h h' : PowerSeries K} :
    dufloSeries h (∑ i, Ass.gen i : Ass K (Fin n)) = dufloSeries h' (∑ i, Ass.gen i) ↔
      ∀ k ≠ 1, PowerSeries.coeff k h = PowerSeries.coeff k h' := by
  have key : ∀ (h : PowerSeries K) (c : Cycle (Fin n)),
      dufloSeries h (∑ i, Ass.gen i : Ass K (Fin n)) c = ∑ w ∈ c.lists.toFinset,
        ((#{i | w = List.replicate w.length i} : K) - 1) * PowerSeries.coeff w.length h := by
    intro h c
    rw [dufloSeries, Ass.cyclicClass_apply]
    refine sum_congr rfl fun w _ => ?_
    rw [map_sub, map_sum, Ass.coeff_evalSeries_sum_gen]
    simp only [Ass.coeff_evalSeries_gen]
    rw [← sum_filter, sum_const, nsmul_eq_mul, sub_mul, one_mul]
  have hlen : ∀ {u w : List (Fin n)}, w ∈ (u : Cycle (Fin n)).lists.toFinset → w.Perm u :=
    fun hw => by
      rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq, Cycle.coe_eq_coe] at hw
      exact hw.perm
  refine ⟨fun e k hk => ?_, fun e => funext fun c => ?_⟩
  · -- a word of length `k` that is no power of one letter
    obtain ⟨u, rfl, hN⟩ : ∃ u : List (Fin n), u.length = k ∧
        ∑ w ∈ (u : Cycle (Fin n)).lists.toFinset,
          ((#{i | w = List.replicate w.length i} : K) - 1) ≠ 0 := by
      rcases k with _ | _ | k
      · refine ⟨[], rfl, ?_⟩
        rw [Cycle.lists_coe, List.cyclicPermutations_nil]
        simpa [sub_eq_zero] using (by omega : n ≠ 1)
      · exact absurd rfl hk
      · refine ⟨⟨1, hn⟩ :: List.replicate (k + 1) ⟨0, by omega⟩, by simp, ?_⟩
        rw [sum_congr rfl fun w hw => show ((#{i | w = List.replicate w.length i} : K) - 1) = -1
          from ?_, sum_const, smul_neg, neg_ne_zero, nsmul_one, Nat.cast_ne_zero, card_ne_zero]
        · exact ⟨_, Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)⟩
        rw [filter_eq_empty_iff.2 fun i _ hi => ?_, card_empty, Nat.cast_zero, zero_sub]
        have h1 := List.eq_of_mem_replicate (hi ▸ (hlen hw).mem_iff.2 (List.mem_cons_self ..))
        have h0 := List.eq_of_mem_replicate (hi ▸ (hlen hw).mem_iff.2
          (List.mem_cons_of_mem _ (List.mem_replicate.2 ⟨k.succ_ne_zero, rfl⟩)))
        exact absurd (h1.trans h0.symm) (by simp)
    have hv : ∀ h : PowerSeries K, dufloSeries h (∑ i, Ass.gen i : Ass K (Fin n)) u =
        (∑ w ∈ (u : Cycle (Fin n)).lists.toFinset,
          ((#{i | w = List.replicate w.length i} : K) - 1)) * PowerSeries.coeff u.length h :=
      fun h => by
        rw [key, sum_mul]
        exact sum_congr rfl fun w hw => congrArg _ (by rw [(hlen hw).length_eq])
    exact mul_left_cancel₀ hN ((hv h).symm.trans ((congrFun e u).trans (hv h')))
  · rw [key, key]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hw
      simp [filter_eq]
    · rw [e _ hw]

end GoldmanTuraev

end
