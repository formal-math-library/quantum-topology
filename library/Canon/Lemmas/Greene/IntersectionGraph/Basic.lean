import Canon.Lemmas.Greene.ChangemakerLattice
import Canon.Lemmas.Greene.Interval
import Canon.Lemmas.Greene.StandardPairing

/-!
# Standard vectors of a changemaker lattice as signed intervals

An isometry of the lattice orthogonal to a changemaker with a sum of linear lattices sends each
standard vector to a signed interval.  This file reads off the relation of two such intervals
from the pairing of the standard vectors (Greene, section 4.1).

## Main definitions

* `Greene.LinearModel σ`: an isometry of `perp σ` with a sum of linear lattices.
* `Greene.LinearModel.interval`, `sign`: the signed interval of a standard vector.
* `Greene.IsChangemaker.Unbreakable`: the standard vector of that index is unbreakable.

## Main statements

* `Greene.LinearModel.form_interval_nonpos`: intervals of two unbreakable vectors of norm at
  least three pair to zero or `-1`.
* `Greene.LinearModel.abuts_iff_dotProduct_ne_zero`: for unbreakable vectors, abutting is
  non-zero pairing.
* `Greene.LinearModel.eq_of_isTightAt`: at most one standard vector is tight.
-/

open Finset

namespace Greene

variable {n : ℕ}

/-- An isometry of the lattice orthogonal to `σ` with a sum of linear lattices. -/
structure LinearModel (σ : Fin (n + 1) → ℤ) where
  /-- The sum of linear lattices. -/
  data : LinearLatticeData
  /-- The isometry. -/
  equiv : perp σ ≃ₗ[ℤ] data.lattice
  form_eq : ∀ x y, data.form (equiv x) (equiv y) = perpForm σ x y

/-- The indices of the standard basis. -/
abbrev Idx (n : ℕ) := {j : Fin (n + 1) // j ≠ 0}

variable {σ : Fin (n + 1) → ℤ}

/-- The standard vector of index `j` is unbreakable. -/
def IsChangemaker.Unbreakable (h : IsChangemaker σ) (j : Idx n) : Prop :=
  ¬ IsBreakable (perpForm σ) (h.standard j.2)

/-- A standard vector that is not tight is unbreakable. -/
theorem IsChangemaker.unbreakable_of_not_isTightAt (h : IsChangemaker σ) {j : Idx n}
    (ht : ¬ IsTightAt σ j) : h.Unbreakable j :=
  h.not_isBreakable_standard j.2 ht

namespace LinearModel

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- The pairing of standard vectors in the changemaker lattice is their dot product. -/
theorem perpForm_standard (i j : Idx n) :
    perpForm σ (h.standard i.2) (h.standard j.2) = standardVector σ i ⬝ᵥ standardVector σ j := rfl

/-- Every standard vector is sent to a signed interval. -/
theorem exists_interval (j : Idx n) :
    ∃ (T : M.data.Interval) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      M.equiv (h.standard j.2) = ε • T.vec := by
  have hirr : ¬ IsReducible M.data.form (M.equiv (h.standard j.2)) := by
    rw [isReducible_map_iff M.equiv M.form_eq]
    exact h.not_isReducible_standard j.2
  rcases LinearLatticeData.not_isReducible_iff_interval.1 hirr with h0 | ⟨a, b, hI, he⟩
  · have h1 : h.standard j.2 = 0 := M.equiv.map_eq_zero_iff.1 h0
    have := congrArg (fun v : perp σ => (v : Fin (n + 1) → ℤ) j) h1
    simp [IsChangemaker.standard] at this
  · rcases he with he | he
    · exact ⟨⟨a, b, hI⟩, 1, Or.inl rfl, by rw [one_smul]; exact he⟩
    · exact ⟨⟨a, b, hI⟩, -1, Or.inr rfl, by rw [neg_one_smul]; exact he⟩

/-- The interval of a standard vector. -/
noncomputable def interval (j : Idx n) : M.data.Interval := (M.exists_interval h j).choose

/-- The sign with which a standard vector is its interval. -/
noncomputable def sign (j : Idx n) : ℤ := (M.exists_interval h j).choose_spec.choose

/-- The sign is `1` or `-1`. -/
theorem sign_eq (j : Idx n) : M.sign h j = 1 ∨ M.sign h j = -1 :=
  (M.exists_interval h j).choose_spec.choose_spec.1

/-- The image of a standard vector. -/
theorem equiv_standard (j : Idx n) :
    M.equiv (h.standard j.2) = M.sign h j • (M.interval h j).vec :=
  (M.exists_interval h j).choose_spec.choose_spec.2

/-- The square of the sign is `1`. -/
theorem sign_mul_self (j : Idx n) : M.sign h j * M.sign h j = 1 := by
  rcases M.sign_eq h j with e | e <;> rw [e] <;> rfl

/-- The pairing of standard vectors through their intervals. -/
theorem dotProduct_eq (i j : Idx n) :
    standardVector σ i ⬝ᵥ standardVector σ j =
      M.sign h i * M.sign h j * M.data.form (M.interval h i).vec (M.interval h j).vec := by
  rw [← perpForm_standard h, ← M.form_eq, equiv_standard, equiv_standard]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The pairing of two intervals through their standard vectors. -/
theorem form_interval (i j : Idx n) :
    M.data.form (M.interval h i).vec (M.interval h j).vec =
      M.sign h i * M.sign h j * (standardVector σ i ⬝ᵥ standardVector σ j) := by
  rw [M.dotProduct_eq h i j]
  linear_combination (-(M.data.form (M.interval h i).vec (M.interval h j).vec) *
    M.sign h j * M.sign h j) * M.sign_mul_self h i +
    (-(M.data.form (M.interval h i).vec (M.interval h j).vec)) * M.sign_mul_self h j

/-- An interval has the norm of its standard vector. -/
theorem form_interval_self (j : Idx n) :
    M.data.form (M.interval h j).vec (M.interval h j).vec =
      standardVector σ j ⬝ᵥ standardVector σ j := by
  rw [form_interval, sign_mul_self, one_mul]

/-- The pairing of two intervals has the absolute value of that of the standard vectors. -/
theorem form_interval_eq_or_neg (i j : Idx n) :
    M.data.form (M.interval h i).vec (M.interval h j).vec =
        standardVector σ i ⬝ᵥ standardVector σ j ∨
      M.data.form (M.interval h i).vec (M.interval h j).vec =
        -(standardVector σ i ⬝ᵥ standardVector σ j) := by
  rw [form_interval]
  rcases M.sign_eq h i with e | e <;> rcases M.sign_eq h j with e' | e' <;> rw [e, e'] <;> simp

/-- Different standard vectors have different intervals. -/
theorem interval_ne {i j : Idx n} (hij : i ≠ j) : M.interval h i ≠ M.interval h j := by
  intro e
  have h1 := M.equiv_standard h i
  have h2 := M.equiv_standard h j
  rw [e] at h1
  have h3 : h.standard i.2 = (M.sign h i * M.sign h j) • h.standard j.2 := by
    apply M.equiv.injective
    rw [map_smul, h1, h2, smul_smul, mul_assoc, M.sign_mul_self h j, mul_one]
  have h4 := congrArg (fun v : perp σ => (v : Fin (n + 1) → ℤ) i) h3
  have h5 := congrArg (fun v : perp σ => (v : Fin (n + 1) → ℤ) j) h3
  simp only [IsChangemaker.standard, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    standardVector_self] at h4 h5
  rcases lt_or_gt_of_ne (fun e' => hij (Subtype.ext e') : (i : Fin (n + 1)) ≠ j) with hlt | hlt
  · rw [standardVector_of_gt hlt] at h5
    rcases M.sign_eq h i with e' | e' <;> rcases M.sign_eq h j with e'' | e'' <;>
      rw [e', e''] at h5 <;> omega
  · rw [standardVector_of_gt hlt, mul_zero] at h4
    omega

/-- Unbreakable standard vectors have unbreakable intervals. -/
theorem not_isBreakable_interval {j : Idx n} (hj : h.Unbreakable j) :
    ¬ IsBreakable M.data.form (M.interval h j).vec := by
  intro hb
  refine hj ((isBreakable_map_iff M.equiv M.form_eq).1 ?_)
  rw [equiv_standard]
  rcases M.sign_eq h j with e | e <;> rw [e]
  · rwa [one_smul]
  · rwa [neg_one_smul, isBreakable_neg_iff]

/-- An unbreakable standard vector of norm at least three has one vertex of norm at least three,
of excess the norm less two. -/
theorem exists_heavy {j : Idx n} (hj : h.Unbreakable j)
    (h3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) :
    ∃ z, (M.interval h j).heavy = {z} ∧
      standardVector σ j ⬝ᵥ standardVector σ j = (M.data.excess z : ℤ) + 2 := by
  rw [← M.form_interval_self h j] at h3 ⊢
  exact LinearLatticeData.Interval.exists_heavy_eq_singleton (M.not_isBreakable_interval h hj) h3

/-- A decomposition of a difference or sum of standard vectors into crossing intervals makes it
reducible. -/
theorem isReducible_of_crosses {i j : Idx n}
    (hx : (M.interval h i).Crosses (M.interval h j)) :
    IsReducible (perpForm σ) (h.standard i.2 - (M.sign h i * M.sign h j) • h.standard j.2) := by
  rw [← isReducible_map_iff M.equiv M.form_eq, map_sub, map_smul, equiv_standard, equiv_standard,
    smul_smul, mul_assoc, sign_mul_self, mul_one, ← smul_sub]
  rcases M.sign_eq h i with e | e <;> rw [e]
  · rw [one_smul]; exact hx.isReducible_sub
  · rw [neg_one_smul, isReducible_neg_iff]; exact hx.isReducible_sub

/-- Two unbreakable standard vectors of norm at least three, the first tight, do not have
positively pairing intervals. -/
theorem form_interval_nonpos_of_isTightAt {i j : Idx n} (hne : i ≠ j) (hi : IsTightAt σ i)
    (hj : ¬ IsTightAt σ j) (hiu : h.Unbreakable i)
    (h3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) :
    M.data.form (M.interval h i).vec (M.interval h j).vec ≤ 0 := by
  by_contra hpos
  have hi3 := IsChangemaker.dotProduct_self_of_isTightAt i.2 hi
  obtain ⟨z, hz, hzn⟩ := M.exists_heavy h hiu (by omega)
  obtain ⟨z', hz', hzn'⟩ := M.exists_heavy h (h.unbreakable_of_not_isTightAt hj) h3
  obtain ⟨rfl, hcase⟩ := LinearLatticeData.Interval.heavy_eq_of_form_pos (M.interval_ne h hne)
    hz hz' (not_le.1 hpos)
  have hd := M.form_interval_eq_or_neg h i j
  have hge := IsChangemaker.neg_one_le_standardVector_dotProduct (σ := σ) i.2 j.2
    (fun e => hne (Subtype.ext e))
  have hjn := IsChangemaker.dotProduct_self_of_not_isTightAt hj
  rcases lt_or_gt_of_ne (fun e => hne (Subtype.ext e) : (i : Fin (n + 1)) ≠ j) with hlt | hlt
  · have := IsChangemaker.dotProduct_le_of_isTightAt i.2 hi hj hlt
    rcases hcase with ⟨-, hc⟩ | ⟨-, hc⟩ <;> omega
  · have hle := card_le_card (maxSet_subset σ (j : Fin (n + 1)))
    rw [Fin.card_Iio] at hle
    rw [Fin.lt_def] at hlt
    omega

/-- **The intervals of two unbreakable standard vectors of norm at least three pair to `0` or
`-1`** (Greene, Lemma 4.5). -/
theorem form_interval_nonpos {i j : Idx n} (hne : i ≠ j) (hiu : h.Unbreakable i)
    (hju : h.Unbreakable j) (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i)
    (hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) :
    M.data.form (M.interval h i).vec (M.interval h j).vec ≤ 0 := by
  wlog hlt : (i : Fin (n + 1)) < j generalizing i j with key
  · rw [M.data.form_comm]
    exact key hne.symm hju hiu hj3 hi3
      ((not_lt.1 hlt).lt_of_ne fun e => hne (Subtype.ext e).symm)
  by_cases hi : IsTightAt σ i <;> by_cases hj : IsTightAt σ j
  · by_contra hpos
    obtain ⟨z, hz, hzn⟩ := M.exists_heavy h hiu hi3
    obtain ⟨z', hz', hzn'⟩ := M.exists_heavy h hju hj3
    obtain ⟨rfl, -⟩ := LinearLatticeData.Interval.heavy_eq_of_form_pos (M.interval_ne h hne) hz hz'
      (not_le.1 hpos)
    rw [IsChangemaker.dotProduct_self_of_isTightAt i.2 hi] at hzn
    rw [IsChangemaker.dotProduct_self_of_isTightAt j.2 hj] at hzn'
    rw [Fin.lt_def] at hlt
    omega
  · exact M.form_interval_nonpos_of_isTightAt h hne hi hj hiu hj3
  · rw [M.data.form_comm]
    exact M.form_interval_nonpos_of_isTightAt h hne.symm hj hi hju hi3
  by_contra hpos
  obtain ⟨z, hz, hzn⟩ := M.exists_heavy h hiu hi3
  obtain ⟨z', hz', hzn'⟩ := M.exists_heavy h hju hj3
  obtain ⟨rfl, hcase⟩ := LinearLatticeData.Interval.heavy_eq_of_form_pos (M.interval_ne h hne) hz
    hz' (not_le.1 hpos)
  have hni := IsChangemaker.dotProduct_self_of_not_isTightAt hi
  have hnj := IsChangemaker.dotProduct_self_of_not_isTightAt hj
  have hdot := IsChangemaker.dotProduct_standardVector_eq_card hi hj hlt
  have hfs := M.form_interval h i j
  have hge := IsChangemaker.neg_one_le_standardVector_dotProduct (σ := σ) i.2 j.2 hlt.ne
  have hcard : (maxSet σ i).card = (maxSet σ j).card := by omega
  have hint1 : (maxSet σ i ∩ maxSet σ j).card ≤ (maxSet σ i).card :=
    card_le_card inter_subset_left
  have hint2 : (i : Fin (n + 1)) ∈ maxSet σ j →
      (maxSet σ i ∩ maxSet σ j).card + 1 ≤ (maxSet σ j).card := fun hm => by
    have hnot : (i : Fin (n + 1)) ∉ maxSet σ i ∩ maxSet σ j :=
      fun hm' => lt_irrefl _ (lt_of_mem_maxSet (mem_inter.1 hm').1)
    rw [← card_insert_of_notMem hnot]
    exact card_le_card (insert_subset hm inter_subset_right)
  rcases eq_or_eq_neg_of_sq_eq_sq (M.sign h i * M.sign h j) 1 (by
    rw [mul_pow, sq, sq, sign_mul_self, sign_mul_self]; norm_num) with hs | hs
  · -- equal signs
    rw [hs, one_mul] at hfs
    have hnm : (i : Fin (n + 1)) ∉ maxSet σ j := fun hm => by
      rw [if_pos hm] at hdot
      have := hint2 hm
      rcases hcase with ⟨-, hc⟩ | ⟨-, hc⟩ <;> omega
    rw [if_neg hnm, sub_zero] at hdot
    rcases hcase with ⟨-, hc⟩ | ⟨hx, hc⟩
    · exact IsChangemaker.maxSet_ne h i.2 hi hj hlt hnm (by omega)
        (eq_of_subset_of_card_le (inter_eq_left.1
          (eq_of_subset_of_card_le inter_subset_left (by omega))) (by omega))
    · obtain ⟨k, l, hki, hkj, hli, hlj, hkl, hv, hσk, hσi⟩ :=
        IsChangemaker.exists_four_of_dotProduct_add_one_eq_card h i.2 hi hj hlt hcard hnm
          (by omega) (by omega)
      have hred := M.isReducible_of_crosses h hx
      rw [hs, one_smul, ← neg_sub, isReducible_neg_iff] at hred
      refine not_isReducible_of_forall (fun x y hx0 hy0 hxne hyne hxy hB => ?_) hred
      replace hxy : x + y = fun m => (if m = k then 1 else 0) + (if m = (i : Fin (n + 1)) then 1
          else 0) - (if m = (j : Fin (n + 1)) then 1 else 0) - (if m = l then 1 else 0) := by
        rw [← hv]; exact hxy
      have hval := fun m => congrFun hxy m
      simp only [Pi.add_apply] at hval
      have hz := exists_mul_eq_zero_of_add_eq (x := x) (y := y) (fun m => by
        rw [hval m, abs_le]
        split_ifs <;> omega) hB
      -- whichever part carries the entry at `j` balances it by `σ k`, `σ i` or not at all
      have hsum : ∀ w : Fin (n + 1) → ℤ, w ⬝ᵥ σ = 0 → (∀ m, w m = 0 ∨ w m = x m + y m) →
          w k * σ k + w i * σ i + w j * σ j + w l * σ l = 0 := fun w hw hwm => by
        have e : ∑ m, w m * σ m = 0 := hw
        rw [← add_sum_erase _ _ (mem_univ k),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hki.symm, mem_univ (i : Fin (n + 1))⟩),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hlt.ne', mem_erase.2 ⟨hkj.symm, mem_univ _⟩⟩),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hlj, mem_erase.2 ⟨hli,
            mem_erase.2 ⟨hkl.symm, mem_univ l⟩⟩⟩),
          sum_eq_zero fun m hm => ?_] at e
        · linarith
        · simp only [mem_erase] at hm
          rcases hwm m with e' | e'
          · simp [e']
          · rw [e', hval m]; simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
      have hx' : ∀ m, x m = 0 ∨ x m = x m + y m := fun m => by
        rcases mul_eq_zero.1 (hz m) with e | e <;> simp [e]
      have hy' : ∀ m, y m = 0 ∨ y m = x m + y m := fun m => by
        rcases mul_eq_zero.1 (hz m) with e | e <;> simp [e]
      have hne0 : ∀ w : Fin (n + 1) → ℤ, w ≠ 0 → (∀ m, w m = 0 ∨ w m = x m + y m) →
          w k ≠ 0 ∨ w i ≠ 0 ∨ w j ≠ 0 ∨ w l ≠ 0 := fun w hw hwm => by
        by_contra hc
        simp only [ne_eq, not_or, not_not] at hc
        refine hw (funext fun m => ?_)
        rcases hwm m with e | e
        · exact e
        · by_cases h1 : m = k
          · exact h1 ▸ hc.1
          by_cases h2 : m = i
          · exact h2 ▸ hc.2.1
          by_cases h4 : m = j
          · exact h4 ▸ hc.2.2.1
          by_cases h5 : m = l
          · exact h5 ▸ hc.2.2.2
          rw [e, hval m]
          simp [h1, h2, h4, h5]
      have hk' := hval k
      have hi' := hval i
      have hj' := hval j
      have hl' := hval l
      simp only [hki, hki.symm, hkj, hkj.symm, hkl, hkl.symm, hli, hli.symm, hlj, hlj.symm,
        hlt.ne, hlt.ne', if_true, if_false] at hk' hi' hj' hl'
      have sx := hsum x hx0 hx'
      have sy := hsum y hy0 hy'
      have := hne0 x hxne hx'
      have := hne0 y hyne hy'
      have := h.pos k
      have := h.pos (i : Fin (n + 1))
      have := h.pos (j : Fin (n + 1))
      have := h.pos l
      rcases mul_eq_zero.1 (hz k) with e1 | e1 <;>
        rcases mul_eq_zero.1 (hz i) with e2 | e2 <;>
        rcases mul_eq_zero.1 (hz j) with e3 | e3 <;>
        rcases mul_eq_zero.1 (hz l) with e4 | e4 <;>
        simp only [e1, e2, e3, e4, zero_add, add_zero] at * <;>
        simp only [hk', hi', hj', hl', zero_mul, one_mul, neg_mul, zero_sub, sub_zero] at * <;>
        omega
  · -- opposite signs
    rw [hs] at hfs
    have hm : (i : Fin (n + 1)) ∈ maxSet σ j := by
      by_contra hm
      rw [if_neg hm] at hdot
      rcases hcase with ⟨-, hc⟩ | ⟨-, hc⟩ <;> omega
    rw [if_pos hm] at hdot
    rcases hcase with ⟨-, hc⟩ | ⟨hx, hc⟩
    · omega
    have hdis : maxSet σ i ∩ maxSet σ j = ∅ := card_eq_zero.1 (by omega)
    have hred := M.isReducible_of_crosses h hx
    rw [hs, neg_one_smul, sub_neg_eq_add] at hred
    refine not_isReducible_of_forall (fun x y hx0 hy0 hxne hyne hxy hB => ?_) hred
    replace hxy : x + y = standardVector σ i + standardVector σ j := hxy
    have hval : ∀ m, x m + y m = if m = (j : Fin (n + 1)) then -1 else
        if m = (i : Fin (n + 1)) then 0 else
        if m ∈ maxSet σ i ∨ m ∈ maxSet σ j then 1 else 0 := fun m => by
      rw [← Pi.add_apply x y m, hxy, Pi.add_apply, standardVector_of_not_isTightAt hi,
        standardVector_of_not_isTightAt hj]
      by_cases h1 : m = j
      · subst h1
        have hji : (j : Fin (n + 1)) ∉ maxSet σ i := fun hm' =>
          lt_asymm hlt (lt_of_mem_maxSet hm')
        simp [hlt.ne', hji]
      by_cases h2 : m = i
      · subst h2
        simp [h1, hm]
      have hnot : ¬(m ∈ maxSet σ i ∧ m ∈ maxSet σ j) := fun hmm => by
        have := mem_inter.2 hmm
        rw [hdis] at this
        exact notMem_empty m this
      by_cases h4 : m ∈ maxSet σ i
      · have h5 : m ∉ maxSet σ j := fun h5 => hnot ⟨h4, h5⟩
        simp [h1, h2, h4, h5]
      · by_cases h5 : m ∈ maxSet σ j <;> simp [h1, h2, h4, h5]
    have hz := exists_mul_eq_zero_of_add_eq (x := x) (y := y)
      (fun m => by rw [hval m, abs_le]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩) hB
    exact (h.eq_zero_or_eq_zero_of_mul_eq_zero hx0 hy0 rfl (j := j)
      (fun m hm' => by simp only [Pi.add_apply, hval m, if_neg hm']; split_ifs <;> norm_num)
      hz).elim hxne hyne

/-- The vertex of norm at least three of one unbreakable standard vector is outside the interval
of another one of norm at least three (Greene, Corollary 4.6). -/
theorem not_mem_of_heavy {i j : Idx n} (hne : i ≠ j) (hiu : h.Unbreakable i)
    (hju : h.Unbreakable j) (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i)
    (hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) {z : ℕ}
    (hz : (M.interval h i).heavy = {z}) :
    ¬ ((M.interval h j).left ≤ z ∧ z < (M.interval h j).right) := by
  intro hin
  have hc := LinearLatticeData.Interval.commonExcess_eq_ite hz (M.interval h j)
  rw [if_pos hin] at hc
  have hzm : z ∈ (M.interval h i).heavy := by rw [hz]; exact mem_singleton_self z
  have hzi := mem_filter.1 hzm
  rw [mem_Ico] at hzi
  have hle := M.form_interval_nonpos h hne hiu hju hi3 hj3
  rcases LinearLatticeData.Interval.relation_cases (M.interval_ne h hne) with h' | h' | h' | h'
  · have hcons := h'.1
    simp only [LinearLatticeData.Interval.Consecutive] at hcons
    omega
  · omega
  · omega
  · have hd := h'.1
    simp only [LinearLatticeData.Interval.Distant] at hd
    omega

/-- The intervals of two unbreakable standard vectors of which one has norm two pair to at most
one in absolute value, and abut exactly when the pairing is non-zero. -/
theorem abuts_iff_of_norm_eq_two {i j : Idx n} (hne : i ≠ j)
    (hj : standardVector σ j ⬝ᵥ standardVector σ j = 2) :
    ((M.interval h i).Abuts (M.interval h j) ↔
        M.data.form (M.interval h i).vec (M.interval h j).vec ≠ 0) ∧
      |M.data.form (M.interval h i).vec (M.interval h j).vec| ≤ 1 := by
  have hself := M.form_interval_self h j
  rw [LinearLatticeData.Interval.form_self, hj] at hself
  have hle := (M.interval h j).commonExcess_le_self (M.interval h i)
  have hge := (M.interval h i).commonExcess_nonneg (M.interval h j)
  rw [LinearLatticeData.Interval.commonExcess_comm] at hle
  rcases LinearLatticeData.Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨⟨-, hr⟩, hnc, hf⟩ | ⟨-, hnc, hr, hf⟩
  · rw [hf]; exact ⟨iff_of_true ⟨M.interval_ne h hne, Or.inl hr⟩ (by omega), by norm_num⟩
  · rw [hf, abs_le]
    exact ⟨iff_of_true ⟨M.interval_ne h hne, Or.inr hr⟩ (by omega), by omega, by omega⟩
  · rw [hf, abs_le]
    exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by omega, by omega⟩
  · rw [hf]; exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by norm_num⟩

/-- **For unbreakable standard vectors, abutting intervals are the non-zero pairings**, all of
absolute value one (Greene, Lemma 4.5). -/
theorem abuts_iff_dotProduct_ne_zero {i j : Idx n} (hne : i ≠ j) (hiu : h.Unbreakable i)
    (hju : h.Unbreakable j) :
    ((M.interval h i).Abuts (M.interval h j) ↔
        standardVector σ i ⬝ᵥ standardVector σ j ≠ 0) ∧
      |standardVector σ i ⬝ᵥ standardVector σ j| ≤ 1 := by
  suffices hs : ((M.interval h i).Abuts (M.interval h j) ↔
      M.data.form (M.interval h i).vec (M.interval h j).vec ≠ 0) ∧
      |M.data.form (M.interval h i).vec (M.interval h j).vec| ≤ 1 by
    rcases M.form_interval_eq_or_neg h i j with e | e <;> rw [e] at hs
    · exact hs
    · rwa [neg_ne_zero, abs_neg] at hs
  have h2i := h.two_le_dotProduct_self i.2
  have h2j := h.two_le_dotProduct_self j.2
  by_cases hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j
  swap
  · exact M.abuts_iff_of_norm_eq_two h hne (by omega)
  by_cases hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i
  swap
  · have := M.abuts_iff_of_norm_eq_two h hne.symm (i := j) (j := i) (by omega)
    rw [M.data.form_comm] at this
    exact ⟨⟨fun ha => this.1.1 ha.symm, fun hf => (this.1.2 hf).symm⟩, this.2⟩
  have hle := M.form_interval_nonpos h hne hiu hju hi3 hj3
  have hge := (M.interval h i).commonExcess_nonneg (M.interval h j)
  rcases LinearLatticeData.Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨⟨-, hr⟩, hnc, hf⟩ | ⟨-, hnc, hr, hf⟩
  · rw [hf]; exact ⟨iff_of_true ⟨M.interval_ne h hne, Or.inl hr⟩ (by omega), by norm_num⟩
  · omega
  · rw [hf, abs_le]
    exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by omega, by omega⟩
  · rw [hf]; exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by norm_num⟩

/-- **At most one standard vector is tight** (Greene, Lemma 4.3(1)). -/
theorem eq_of_isTightAt (M : LinearModel σ) (h : IsChangemaker σ) {t j : Idx n}
    (ht : IsTightAt σ t) (hj : IsTightAt σ j) : t = j := by
  by_contra hne
  wlog hlt : (t : Fin (n + 1)) < j generalizing t j with key
  · exact key hj ht (fun e => hne e.symm)
      ((not_lt.1 hlt).lt_of_ne fun e => hne (Subtype.ext e).symm)
  have hd := IsChangemaker.dotProduct_of_isTightAt_of_isTightAt t.2 ht hj hlt
  have hnt := IsChangemaker.dotProduct_self_of_isTightAt t.2 ht
  have hnj := IsChangemaker.dotProduct_self_of_isTightAt j.2 hj
  have hfs := M.form_interval h t j
  have hge := (M.interval h t).commonExcess_nonneg (M.interval h j)
  have hself := M.form_interval_self h t
  have hself' := M.form_interval_self h j
  rw [LinearLatticeData.Interval.form_self] at hself hself'
  have hlt' := Fin.lt_def.1 hlt
  rcases eq_or_eq_neg_of_sq_eq_sq (M.sign h t * M.sign h j) 1 (by
    rw [mul_pow, sq, sq, sign_mul_self, sign_mul_self]; norm_num) with hs | hs <;>
    rw [hs] at hfs <;>
    rcases LinearLatticeData.Interval.relation_cases (M.interval_ne h hne) with
      h' | h' | ⟨hx, -, h'⟩ | ⟨-, -, -, h'⟩
  all_goals try omega
  · -- a shared end makes one interval part of the other
    have hr := h'.1
    simp only [LinearLatticeData.Interval.SharesEnd] at hr
    have : (M.interval h t).commonExcess (M.interval h j) =
          (M.interval h t).commonExcess (M.interval h t) ∨
        (M.interval h t).commonExcess (M.interval h j) =
          (M.interval h j).commonExcess (M.interval h j) := by
      simp only [LinearLatticeData.Interval.commonExcess, max_self, min_self]
      rcases le_total (M.interval h t).left (M.interval h j).left with h1 | h1 <;>
        rcases le_total (M.interval h t).right (M.interval h j).right with h2 | h2 <;>
        rcases hr with hr | hr <;>
        first
          | (left; congr 1; congr 1 <;> omega)
          | (right; congr 1; congr 1 <;> omega)
    omega
  · have hred := M.isReducible_of_crosses h hx
    rw [hs, one_smul, ← neg_sub, isReducible_neg_iff] at hred
    exact h.not_isReducible_tight_sub_tight t.2 j.2 hlt ht hj hred

/-- A standard vector other than that of a tight index is unbreakable. -/
theorem unbreakable_of_ne (M : LinearModel σ) (h : IsChangemaker σ) {t j : Idx n}
    (ht : IsTightAt σ t) (hne : j ≠ t) : h.Unbreakable j :=
  h.unbreakable_of_not_isTightAt fun hj => hne (M.eq_of_isTightAt h hj ht)

end LinearModel

end Greene
