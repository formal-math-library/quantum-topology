/-
Complete and elementary functions of a finite set of elements and their residue sums.
-/
import Canon.Lemmas.SymmetricFunction.JacobiTrudiBialternant
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

/-!
# Symmetric functions of the variables on a facet

In the colouring model of foams a facet of label `a` carries a set of `a` of the variables.  This
file proves the identities that the blister, the nilHecke and the bubble relations need there.

* `FoamCat.SymModel.completeOn`, `FoamCat.SymModel.signedElemOn`: the complete functions and the
  signed elementary functions of the elements indexed by a finite set.
* `FoamCat.SymModel.sum_signedElemOn_mul_completeOn`: their generating series are inverse.
* `FoamCat.SymModel.sum_pow_div_prod_erase`: the residue sums of the powers are complete
  functions.
-/

namespace FoamCat.SymModel

open Finset

section Ring

variable {C : Type*} [CommRing C] {ι : Type*} (x : ι → C)

/-- The generating series of the complete functions of the elements indexed by `S`. -/
noncomputable def completeSeries (S : Finset ι) : PowerSeries C :=
  ∏ i ∈ S, JacobiTrudi.geomSeries (x i)

/-- The `k`-th complete function of the elements indexed by `S`. -/
noncomputable def completeOn (S : Finset ι) (k : ℕ) : C :=
  PowerSeries.coeff k (completeSeries x S)

/-- The generating series `∏ i ∈ S, (1 - x i X)` of the signed elementary functions. -/
noncomputable def signedElemSeries (S : Finset ι) : PowerSeries C :=
  ∏ i ∈ S, (1 - PowerSeries.C (x i) * PowerSeries.X)

/-- The `k`-th elementary function of the elements indexed by `S`, times `(-1) ^ k`. -/
noncomputable def signedElemOn (S : Finset ι) (k : ℕ) : C :=
  PowerSeries.coeff k (signedElemSeries x S)

/-- The two generating series are inverse to each other. -/
theorem signedElemSeries_mul_completeSeries (S : Finset ι) :
    signedElemSeries x S * completeSeries x S = 1 := by
  rw [signedElemSeries, completeSeries, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_comm, JacobiTrudi.geomSeries_mul]

/-- The alternating sum of elementary times complete functions vanishes in positive degree. -/
theorem sum_signedElemOn_mul_completeOn (S : Finset ι) (k : ℕ) :
    ∑ r ∈ range (k + 1), signedElemOn x S r * completeOn x S (k - r) =
      if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_one, ← signedElemSeries_mul_completeSeries x S, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The complete function of degree zero is one. -/
@[simp]
theorem completeOn_zero (S : Finset ι) : completeOn x S 0 = 1 := by
  rw [completeOn, completeSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [JacobiTrudi.geomSeries]

/-- The elementary function of degree zero is one. -/
@[simp]
theorem signedElemOn_zero (S : Finset ι) : signedElemOn x S 0 = 1 := by
  rw [signedElemOn, signedElemSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  exact prod_eq_one fun i _ => by simp

/-- The complete functions of a single element are its powers. -/
theorem completeOn_singleton (a : ι) (k : ℕ) : completeOn x {a} k = x a ^ k := by
  simp [completeOn, completeSeries, JacobiTrudi.geomSeries]

/-- The elementary functions of degree beyond the number of elements vanish. -/
theorem signedElemOn_eq_zero (S : Finset ι) {k : ℕ} (hk : S.card < k) :
    signedElemOn x S k = 0 := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [signedElemOn, signedElemSeries, PowerSeries.coeff_one, show k ≠ 0 by
      simp at hk; omega]
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hk
    obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have h1 := ih (k := k + 1) (by omega)
    have h2 := ih (k := k) (by omega)
    rw [signedElemOn, signedElemSeries] at h1 h2
    rw [signedElemOn, signedElemSeries, prod_insert ha, sub_mul, one_mul, map_sub, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, h1, h2, mul_zero, sub_zero]

/-- Adding an element: the elementary functions. -/
theorem signedElemOn_insert [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) (k : ℕ) :
    signedElemOn x (insert a S) (k + 1) =
      signedElemOn x S (k + 1) - x a * signedElemOn x S k := by
  rw [signedElemOn, signedElemSeries, prod_insert ha, sub_mul, one_mul, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rfl

/-- Removing either of two elements from the complete functions. -/
theorem completeOn_erase_sub_erase [DecidableEq ι] {a b : ι} {S : Finset ι} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) (k : ℕ) :
    completeOn x (S.erase b) (k + 1) - completeOn x (S.erase a) (k + 1) =
      (x a - x b) * completeOn x S k := by
  have h : completeSeries x (S.erase b) - completeSeries x (S.erase a) =
      PowerSeries.C (x a - x b) * (PowerSeries.X * completeSeries x S) := by
    have ea : completeSeries x (S.erase b) = JacobiTrudi.geomSeries (x a) *
        completeSeries x ((S.erase b).erase a) :=
      (mul_prod_erase _ _ (mem_erase.2 ⟨hab, ha⟩)).symm
    have eb : completeSeries x (S.erase a) = JacobiTrudi.geomSeries (x b) *
        completeSeries x ((S.erase b).erase a) := by
      rw [erase_right_comm]
      exact (mul_prod_erase _ _ (mem_erase.2 ⟨hab.symm, hb⟩)).symm
    have e : completeSeries x S = JacobiTrudi.geomSeries (x b) *
        completeSeries x (S.erase b) :=
      (mul_prod_erase _ _ hb).symm
    have g₁ := JacobiTrudi.geomSeries_mul (x a)
    have g₂ := JacobiTrudi.geomSeries_mul (x b)
    rw [e, ea, eb, map_sub]
    linear_combination (completeSeries x ((S.erase b).erase a) * JacobiTrudi.geomSeries (x b)) *
      g₁ - (completeSeries x ((S.erase b).erase a) * JacobiTrudi.geomSeries (x a)) * g₂
  have h' := congrArg (PowerSeries.coeff (k + 1)) h
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h'
  exact h'

end Ring

section Field

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (x : ι → K)

/-- The residue sum of the power `k` over the elements indexed by `S`. -/
noncomputable def residueSum (S : Finset ι) (k : ℕ) : K :=
  ∑ i ∈ S, x i ^ k / ∏ j ∈ S.erase i, (x i - x j)

/-- Removing either of two elements from a residue sum. -/
theorem residueSum_erase_sub_erase {a b : ι} {S : Finset ι} (hx : Set.InjOn x S) (ha : a ∈ S)
    (hb : b ∈ S) (k : ℕ) :
    residueSum x (S.erase b) k - residueSum x (S.erase a) k =
      (x a - x b) * residueSum x S k := by
  have hsum : ∀ c ∈ S, residueSum x (S.erase c) k =
      ∑ i ∈ S, x i ^ k * (x i - x c) / ∏ j ∈ S.erase i, (x i - x j) := by
    intro c hc
    rw [residueSum, ← add_sum_erase S _ hc, sub_self, mul_zero, zero_div, zero_add]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hic, hiS⟩ := mem_erase.1 hi
    have hne : x i - x c ≠ 0 := sub_ne_zero.2 fun e => hic (hx hiS hc e)
    rw [← mul_prod_erase (S.erase i) (fun j => x i - x j) (mem_erase.2 ⟨Ne.symm hic, hc⟩),
      mul_comm (x i ^ k), mul_div_mul_left _ _ hne, erase_right_comm]
  rw [hsum b hb, hsum a ha, ← sum_sub_distrib, residueSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_div, ← mul_div_assoc]
  ring

/-- **The residue sums are the complete functions**: the sum of `x i ^ k / ∏ (x i - x j)` over
`i ∈ S`, the product over the other elements of `S`, is the complete function of degree
`k + 1 - |S|` of `S`, and zero when `k + 1 < |S|`. -/
theorem sum_pow_div_prod_erase {S : Finset ι} (hx : Set.InjOn x S) (hS : S.Nonempty) (k : ℕ) :
    residueSum x S k = if S.card ≤ k + 1 then completeOn x S (k + 1 - S.card) else 0 := by
  induction S using Finset.strongInduction generalizing k with
  | H S ih =>
    obtain ⟨a, ha⟩ := hS
    by_cases h1 : S = {a}
    · subst h1
      simp [residueSum, completeOn_singleton]
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_contra h
      push Not at h
      exact h1 (Finset.eq_singleton_iff_unique_mem.2 ⟨ha, h⟩)
    have hne : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hba (hx hb ha e.symm)
    have hcard := Finset.one_lt_card.2 ⟨a, ha, b, hb, hba.symm⟩
    have key := residueSum_erase_sub_erase x hx ha hb k
    rw [ih _ (erase_ssubset hb) (hx.mono (by exact_mod_cast erase_subset b S))
        ⟨a, mem_erase.2 ⟨hba.symm, ha⟩⟩,
      ih _ (erase_ssubset ha) (hx.mono (by exact_mod_cast erase_subset a S))
        ⟨b, mem_erase.2 ⟨hba, hb⟩⟩, card_erase_of_mem ha, card_erase_of_mem hb] at key
    refine mul_left_cancel₀ hne (key.symm.trans ?_)
    by_cases hk : S.card ≤ k + 1
    · rw [if_pos (by omega), if_pos (by omega), if_pos hk,
        show k + 1 - (S.card - 1) = k + 1 - S.card + 1 by omega]
      exact completeOn_erase_sub_erase x ha hb hba.symm _
    · rw [if_neg hk, mul_zero]
      by_cases hk' : S.card - 1 ≤ k + 1
      · rw [if_pos hk', if_pos hk', show k + 1 - (S.card - 1) = 0 by omega, completeOn_zero,
          completeOn_zero, sub_self]
      · rw [if_neg hk', if_neg hk', sub_self]

end Field

end FoamCat.SymModel
