/-
The generating series of the elementary and the complete symmetric polynomials.
-/
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Complete
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Elementary and complete symmetric polynomials

## Main results

* `FurtherTheory.SymmetricLimit.mk_esymm_mul_mk_hsymm`: the series of the signed elementary
  polynomials is inverse to that of the complete ones.
-/

namespace FurtherTheory.SymmetricLimit

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The coefficients of `e_i h_j` count the sets of `i` variables in a monomial. -/
theorem coeff_esymm_mul_hsymm (i j : ℕ) (m : σ →₀ ℕ) :
    coeff m (esymm σ R i * hsymm σ R j) =
      if m.degree = i + j then (m.support.card.choose i : R) else 0 := by
  have hdeg : ∀ t : Finset σ, (∑ a ∈ t, Finsupp.single a 1 : σ →₀ ℕ).degree = t.card := fun t => by
    rw [map_sum]; simp
  have hle : ∀ t : Finset σ,
      (∑ a ∈ t, Finsupp.single a 1 : σ →₀ ℕ) ≤ m ↔ t ⊆ m.support := fun t => by
    have hval : ∀ b, (∑ a ∈ t, Finsupp.single a 1 : σ →₀ ℕ) b = if b ∈ t then 1 else 0 := by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine ⟨fun h a ha => ?_, fun h a => ?_⟩
    · have := h a
      rw [hval, if_pos ha] at this
      rw [Finsupp.mem_support_iff]
      omega
    · rw [hval]
      split_ifs with ha
      · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (h ha))
      · exact Nat.zero_le _
  rw [esymm_eq_sum_monomial, Finset.sum_mul, coeff_sum]
  simp only [coeff_monomial_mul', coeff_hsymm, one_mul, hle]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.powersetCard i Finset.univ).filter (fun t => t ⊆ m.support) =
      Finset.powersetCard i m.support := by
    ext t
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilter]
  have hsub : ∀ t ∈ Finset.powersetCard i m.support,
      ((m - ∑ a ∈ t, Finsupp.single a 1).degree = j ↔ m.degree = i + j) := fun t ht => by
    rw [Finset.mem_powersetCard] at ht
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le ((hle t).2 ht.1))
    rw [map_add, hdeg, ht.2] at h
    omega
  rw [Finset.sum_congr rfl fun t ht => if_congr (hsub t ht) rfl rfl]
  split_ifs <;> simp

/-- **The series `∑ (-1) ^ k e_k T ^ k` is inverse to `∑ h_k T ^ k`.** -/
theorem mk_esymm_mul_mk_hsymm :
    PowerSeries.mk (fun k => (-1) ^ k * esymm σ R k) * PowerSeries.mk (hsymm σ R) = 1 := by
  ext n m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_sum]
  have h : ∀ i ∈ Finset.range n.succ, coeff m (PowerSeries.coeff i
      (PowerSeries.mk fun k => (-1) ^ k * esymm σ R k) * PowerSeries.coeff (n - i)
        (PowerSeries.mk (hsymm σ R))) =
      if m.degree = n then (((-1) ^ i * (m.support.card.choose i : ℤ) : ℤ) : R) else 0 :=
    fun i hi => by
    have hi' : i + (n - i) = n := by have := Finset.mem_range.1 hi; omega
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc,
      show ((-1 : MvPolynomial σ R) ^ i) = C ((-1) ^ i) by simp, coeff_C_mul,
      coeff_esymm_mul_hsymm, hi']
    split_ifs <;> simp
  refine (Finset.sum_congr rfl h).trans ?_
  rw [PowerSeries.coeff_one]
  have hc : m.support.card ≤ m.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ha)
  split_ifs with hm hn hn
  · subst hn
    obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).1 hm
    simp
  · rw [← Int.cast_sum, coeff_zero]
    obtain ⟨c, hcc⟩ : ∃ c, m.support.card = c + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => hn <| by
        rw [← hm, Finsupp.card_support_eq_zero.1 h0, map_zero]
    rw [hcc, Nat.succ_eq_add_one, Int.alternating_sum_range_choose_eq_choose,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, Int.cast_zero]
  · subst hn
    rw [Finset.sum_const_zero, coeff_one, if_neg]
    rintro rfl
    exact hm (map_zero _)
  · rw [Finset.sum_const_zero, coeff_zero]

end FurtherTheory.SymmetricLimit
