import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random edge sets with a rate for each edge

The edges of a finite set fail independently, the edge `e` with probability `p e`.  The main
result compares the mean of an increasing function of the failed edges with its mean over the
events in which a given edge fails.

## Main results

* `FurtherTheorems.ToricThreshold.sum_errorWeight_erase_le`: the mean of `f (E.erase e)` over the
  events in which `e` fails is at most `p e` times the mean of `f`, for increasing `f`.
-/

open Finset

namespace FurtherTheorems.ToricThreshold

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The probability that exactly the edges of `E` fail, when all edges fail independently and the
edge `e` fails with probability `p e`. -/
def errorWeight (p : ι → ℝ) (E : Finset ι) : ℝ := ∏ e, if e ∈ E then p e else 1 - p e

variable {p : ι → ℝ}

/-- Weights are non-negative for rates that are probabilities. -/
theorem errorWeight_nonneg (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) (E : Finset ι) :
    0 ≤ errorWeight p E :=
  prod_nonneg fun e _ => by split_ifs <;> linarith [h0 e, h1 e]

/-- The weight of an edge set as a product over the edges that fail and the others. -/
theorem errorWeight_eq (p : ι → ℝ) (E : Finset ι) :
    errorWeight p E = (∏ e ∈ E, p e) * ∏ e ∈ Eᶜ, (1 - p e) := by
  rw [errorWeight, prod_ite]
  congr 2 <;> ext e <;> simp

/-- The weights of all edge sets add up to one. -/
theorem sum_errorWeight (p : ι → ℝ) : ∑ E, errorWeight p E = 1 := by
  have h := prod_add p (fun e => 1 - p e) univ
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  rw [h]
  exact sum_congr rfl fun E _ => by rw [errorWeight_eq, compl_eq_univ_sdiff]

/-- For an increasing function `f`, the mean of `f (E.erase e)` over the events in which `e` fails
is at most `p e` times the mean of `f`. -/
theorem sum_errorWeight_erase_le (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) {f : Finset ι → ℝ}
    (hf : Monotone f) (e : ι) :
    ∑ E, errorWeight p E * (if e ∈ E then f (E.erase e) else 0) ≤
      p e * ∑ E, errorWeight p E * f E := by
  have hsplit : ∀ F : Finset ι → ℝ,
      ∑ E, F E = ∑ S ∈ (univ.erase e).powerset, (F S + F (insert e S)) := fun F => by
    rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase e univ), insert_erase (mem_univ e),
      powerset_univ]
  rw [hsplit, hsplit, mul_sum]
  refine sum_le_sum fun S hS => ?_
  have heS : e ∉ S := fun h => notMem_erase e univ (mem_powerset.mp hS h)
  have hw : ∀ E : Finset ι, errorWeight p E = (if e ∈ E then p e else 1 - p e) *
      ∏ i ∈ univ.erase e, if i ∈ E then p i else 1 - p i := fun E =>
    (mul_prod_erase _ _ (mem_univ e)).symm
  have hins : (∏ i ∈ univ.erase e, if i ∈ insert e S then p i else 1 - p i) =
      ∏ i ∈ univ.erase e, if i ∈ S then p i else 1 - p i :=
    prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  have hnn : 0 ≤ ∏ i ∈ univ.erase e, if i ∈ S then p i else 1 - p i :=
    prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]
  have hmono := mul_le_mul_of_nonneg_left (hf (subset_insert e S))
    (mul_nonneg (mul_nonneg (h0 e) (h0 e)) hnn)
  rw [hw S, hw (insert e S), hins, if_neg heS, if_neg heS, if_pos (mem_insert_self e S),
    if_pos (mem_insert_self e S), erase_insert heS]
  linarith

/-- If flipping the edges of `Z` makes `C` no likelier, and `E` and `C` differ on all of `Z`, then
the odds of the edges of `Z` in `E` multiply to at most the odds of the others. -/
theorem prod_odds_le (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e < 1) {E C Z : Finset ι}
    (hC : errorWeight p C ≠ 0) (hle : errorWeight p (symmDiff C Z) ≤ errorWeight p C)
    (hZ : Z ⊆ symmDiff E C) :
    ∏ e ∈ Z ∩ E, p e / (1 - p e) ≤ ∏ e ∈ Z \ E, p e / (1 - p e) := by
  have hpos : ∀ A : Finset ι, 0 < ∏ e ∈ A, (1 - p e) := fun A =>
    prod_pos fun e _ => sub_pos.mpr (h1 e)
  have hsplit : ∀ A : Finset ι, errorWeight p A = (∏ e ∈ Z, if e ∈ A then p e else 1 - p e) *
      ∏ e ∈ Zᶜ, if e ∈ A then p e else 1 - p e := fun A => (prod_mul_prod_compl Z _).symm
  have hout : ∏ e ∈ Zᶜ, (if e ∈ symmDiff C Z then p e else 1 - p e) =
      ∏ e ∈ Zᶜ, if e ∈ C then p e else 1 - p e :=
    prod_congr rfl fun e he => by simp [mem_symmDiff, mem_compl.mp he]
  have hmem : ∀ e ∈ Z, (e ∈ C ↔ e ∉ E) := fun e he => by
    have := mem_symmDiff.mp (hZ he)
    tauto
  have hin : ∏ e ∈ Z, (if e ∈ C then p e else 1 - p e) =
      (∏ e ∈ Z ∩ E, (1 - p e)) * ∏ e ∈ Z \ E, p e := by
    rw [← filter_mem_eq_inter, ← filter_notMem_eq_sdiff, ← prod_ite]
    exact prod_congr rfl fun e he => by simp [hmem e he]
  have hin' : ∏ e ∈ Z, (if e ∈ symmDiff C Z then p e else 1 - p e) =
      (∏ e ∈ Z ∩ E, p e) * ∏ e ∈ Z \ E, (1 - p e) := by
    rw [← filter_mem_eq_inter, ← filter_notMem_eq_sdiff, ← prod_ite]
    exact prod_congr rfl fun e he => by simp [mem_symmDiff, he, hmem e he]
  have hA : 0 < ∏ e ∈ Zᶜ, if e ∈ C then p e else 1 - p e := by
    refine (prod_nonneg fun e _ => ?_).lt_of_ne' fun h => hC (by rw [hsplit, h, mul_zero])
    split_ifs
    exacts [h0 e, (sub_pos.mpr (h1 e)).le]
  rw [hsplit, hsplit C, hout, mul_le_mul_iff_left₀ hA, hin, hin'] at hle
  rw [prod_div_distrib, prod_div_distrib, div_le_div_iff₀ (hpos _) (hpos _)]
  linarith

end FurtherTheorems.ToricThreshold
