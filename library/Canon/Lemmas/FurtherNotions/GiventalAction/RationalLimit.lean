/-
Convergent series that have a rational sum.
-/
import Canon.Lemmas.FurtherNotions.GiventalAction.RationalSum
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational sums and limits

Route: by Abel's theorem the generating function tends to the limit of a convergent series.

## Main results

* `FurtherNotions.GiventalAction.IsRationalSum.eq_of_tendsto`: the rational sum of a convergent series
  is its limit.
-/

open Finset Filter Topology

namespace FurtherNotions.GiventalAction

/-- **The rational sum of a convergent series is its limit.** -/
theorem IsRationalSum.eq_of_tendsto {c : ℕ → ℂ} {x l : ℂ} (h : IsRationalSum c x)
    (hl : Tendsto (fun n => ∑ m ∈ range n, c m) atTop (𝓝 l)) : x = l := by
  obtain ⟨q, P, hq, hP, rfl⟩ := h
  have key : ∀ z : ℂ, ‖z‖ < 1 → q.eval z * ∑' m, c m * z ^ m = P.sum fun k w => w * z ^ k :=
    fun z hz => by
      have hf : ∀ i ∉ q.support, q.coeff i * z ^ i = 0 := fun i hi => by
        rw [Polynomial.notMem_support_iff.1 hi, zero_mul]
      have hg := (summable_powerSeries_of_norm_lt_one hl.cauchySeq hz).norm
      have hP' : ∀ k, ∑ p ∈ antidiagonal k, q.coeff p.1 * z ^ p.1 * (c p.2 * z ^ p.2) =
          P k * z ^ k := fun k => by
        rw [hP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.1 hp, pow_add, smul_eq_mul]
        ring
      rw [Polynomial.eval_eq_sum, Polynomial.sum, ← tsum_eq_sum (L := .unconditional ℕ) hf,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (summable_of_ne_finset_zero hf).norm hg]
      simp only [hP']
      exact tsum_eq_sum fun k hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
  have h1 := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  have h0 : (𝓝[<] (1 : ℝ)).map Complex.ofReal ≤ 𝓝 1 :=
    (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds
  have h2 := ((q.continuous.tendsto 1).mono_left h0).mul h1
  have h3 : Tendsto (fun z : ℂ => P.sum fun k w => w * z ^ k) ((𝓝[<] (1 : ℝ)).map Complex.ofReal)
      (𝓝 (P.sum fun _ w => w)) :=
    ((continuous_finsetSum _ fun k _ => by fun_prop).tendsto' 1 _ (by simp [Finsupp.sum])).mono_left
      h0
  rw [hq, one_mul] at h2
  have h4 : ∀ᶠ z in (𝓝[<] (1 : ℝ)).map Complex.ofReal, ‖z‖ < 1 := by
    rw [Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_self (one_pos (α := ℝ)))] with t ht
    simpa [abs_lt] using ht
  exact tendsto_nhds_unique (h3.congr' (h4.mono fun z hz => (key z hz).symm)) h2

end FurtherNotions.GiventalAction
