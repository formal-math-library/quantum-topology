import Canon.Lemmas.Greene.LinearLattice
import Mathlib.Tactic.Linarith

/-!
# Irreducible and breakable vectors of a sum of linear lattices

The irreducible vectors of a sum of linear lattices are the signed intervals, and an interval is
breakable exactly when it contains two vertices of norm at least three.

## Main statements

* `Greene.LinearLatticeData.not_isReducible_iff_interval`.
* `Greene.LinearLatticeData.IsInterval.isBreakable_iff`.
-/

namespace Greene

open Finset

namespace LinearLatticeData

variable {D : LinearLatticeData}

/-- A shorter run inside an interval is an interval. -/
theorem IsInterval.mono {i j k l : ℕ} (h : D.IsInterval i j) (hik : i ≤ k) (hkl : k < l)
    (hlj : l ≤ j) : D.IsInterval k l :=
  ⟨hkl, hlj.trans h.2.1, fun m hm hm' => h.2.2 m (hik.trans hm) (hm'.trans_le hlj)⟩

/-- A sequence without jumps between two positions has equal values at them. -/
theorem eq_of_forall_succ_eq {y : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → y (k + 1) = y k) : y b = y a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih => rw [h b hab (lt_add_one b), ih fun k hk hk' => h k hk (by omega)]

/-- Composition of a vector with a map fixing `0` gives a vector. -/
def mapVec (x : D.lattice) (f : ℤ → ℤ) (hf : f 0 = 0) : D.lattice :=
  ⟨fun m => f ((x : ℕ → ℤ) m), fun m hm => by simp [x.2 m hm, hf]⟩

/-- Truncation of an irreducible vector by a map that is monotone, with monotone complement,
gives zero or the vector itself. -/
theorem mapVec_eq_zero_or_eq {x : D.lattice} (hx : ¬ IsReducible D.form x) (f : ℤ → ℤ)
    (hf0 : f 0 = 0) (hf : Monotone f) (hg : Monotone fun t => t - f t)
    (hfg : ∀ t, 0 ≤ f t * (t - f t)) : mapVec x f hf0 = 0 ∨ mapVec x f hf0 = x := by
  refine not_isReducible_iff.1 hx _ ?_
  rw [form_apply, ambientForm_apply]
  refine sum_nonneg fun m _ => add_nonneg (mul_nonneg (Int.natCast_nonneg _) ?_) ?_
  · simpa [mapVec] using hfg _
  · simp only [mapVec, Submodule.coe_sub, Pi.sub_apply]
    rcases le_total ((x : ℕ → ℤ) m) ((x : ℕ → ℤ) (m + 1)) with h | h
    · exact mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf h)) (sub_nonpos.2 (hg h))

/-- An irreducible vector has all coordinates non-negative or all non-positive. -/
theorem nonneg_or_nonpos {x : D.lattice} (hx : ¬ IsReducible D.form x) :
    (∀ m, 0 ≤ (x : ℕ → ℤ) m) ∨ ∀ m, (x : ℕ → ℤ) m ≤ 0 := by
  rcases mapVec_eq_zero_or_eq hx (fun t => max t 0) (max_self 0)
    (fun a b h => max_le_max h le_rfl) (fun a b h => by simp only; omega)
    (fun t => by
      rcases le_total t 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]) with h | h
  · refine Or.inr fun m => ?_
    have := congrArg (fun v : D.lattice => (v : ℕ → ℤ) m) h
    simp [mapVec] at this; omega
  · refine Or.inl fun m => ?_
    have := congrArg (fun v : D.lattice => (v : ℕ → ℤ) m) h
    simp [mapVec] at this; omega

/-- A non-negative nonzero irreducible vector is the class of an interval. -/
theorem exists_eq_vec_of_nonneg {x : D.lattice} (hx : ¬ IsReducible D.form x) (hx0 : x ≠ 0)
    (hpos : ∀ m, 0 ≤ (x : ℕ → ℤ) m) :
    ∃ i j, ∃ h : D.IsInterval i j, x = h.vec := by
  have hle : ∀ m, (x : ℕ → ℤ) m ≤ 1 := by
    rcases mapVec_eq_zero_or_eq hx (fun t => min t 1) (by norm_num)
      (fun a b h => min_le_min h le_rfl) (fun a b h => by simp only; omega)
      (fun t => by
        rcases le_total t 1 with h | h
        · simp [min_eq_left h]
        · simp [min_eq_right h]; omega) with h | h
    · refine absurd ?_ hx0
      ext m
      have := congrArg (fun v : D.lattice => (v : ℕ → ℤ) m) h
      have := hpos m
      simp [mapVec] at *
      omega
    · intro m
      have := congrArg (fun v : D.lattice => (v : ℕ → ℤ) m) h
      simp [mapVec] at this; omega
  have hex : ∃ m, (x : ℕ → ℤ) m = 1 := by
    by_contra hc
    refine hx0 (Subtype.ext (funext fun m => ?_))
    have : (x : ℕ → ℤ) m ≠ 1 := fun h => hc ⟨m, h⟩
    have := hle m
    have := hpos m
    simp; omega
  classical
  set i := Nat.find hex with hi_def
  have hi : (x : ℕ → ℤ) i = 1 := Nat.find_spec hex
  have hiN : i < D.length := by
    by_contra hc
    have := D.apply_of_length_le x (not_lt.1 hc)
    omega
  have hend : ∃ m, i ≤ m ∧ (x : ℕ → ℤ) m = 0 :=
    ⟨D.length, hiN.le, D.apply_of_length_le x le_rfl⟩
  set j := Nat.find hend with hj_def
  obtain ⟨hij, hj⟩ := Nat.find_spec hend
  rw [← hj_def] at hij hj
  have hij' : i < j := by
    rcases eq_or_lt_of_le hij with h | h
    · rw [← h] at hj; omega
    · exact h
  have hjN : j ≤ D.length := Nat.find_min' hend ⟨hiN.le, D.apply_of_length_le x le_rfl⟩
  have hone : ∀ m, i ≤ m → m < j → (x : ℕ → ℤ) m = 1 := fun m h h' => by
    have hne : (x : ℕ → ℤ) m ≠ 0 := fun h0 => Nat.find_min hend h' ⟨h, h0⟩
    have := hle m
    have := hpos m
    omega
  have hbefore : ∀ m, m < i → (x : ℕ → ℤ) m = 0 := fun m h => by
    have hne : (x : ℕ → ℤ) m ≠ 1 := Nat.find_min hex h
    have := hle m
    have := hpos m
    omega
  have hI : D.IsInterval i j := ⟨hij', hjN, fun m h h' hg => by
    have := hone m h h'
    have := x.2 m (Or.inl hg)
    omega⟩
  refine ⟨i, j, hI, ?_⟩
  have hpair : 0 ≤ D.form hI.vec (x - hI.vec) := by
    rw [form_apply, ambientForm_apply]
    refine sum_nonneg fun m _ => add_nonneg (mul_nonneg (Int.natCast_nonneg _) ?_) ?_
    · simp only [IsInterval.vec, indicator, Submodule.coe_sub, Pi.sub_apply]
      split_ifs with h
      · simp [hone m h.1 h.2]
      · simp
    · simp only [IsInterval.vec, Submodule.coe_sub, Pi.sub_apply]
      rw [show ∀ a b c d : ℤ, a - b - (c - d) = a - c - (b - d) from fun a b c d => by ring,
        indicator_succ_sub hij' m]
      split_ifs with h1 h2 h2
      · omega
      · have : (x : ℕ → ℤ) m = 0 := hbefore m (by omega)
        have : (x : ℕ → ℤ) (m + 1) = 1 := h1 ▸ hi
        simp; omega
      · have : (x : ℕ → ℤ) m = 1 := hone m (by omega) (by omega)
        have : (x : ℕ → ℤ) (m + 1) = 0 := h2 ▸ hj
        simp; omega
      · simp
  rcases not_isReducible_iff.1 hx hI.vec hpair with h | h
  · exact absurd h hI.vec_ne_zero
  · exact h.symm

/-- The product of an integer and its complement in `0`, `1` or `-1` is non-positive. -/
theorem mul_sub_nonpos {d t : ℤ} (ht : t = 0 ∨ t = 1 ∨ t = -1) : d * (t - d) ≤ 0 := by
  rcases ht with rfl | rfl | rfl <;>
    rcases lt_trichotomy d 0 with h | rfl | h <;> nlinarith

/-- The class of an interval is irreducible. -/
theorem IsInterval.not_isReducible {i j : ℕ} (h : D.IsInterval i j) :
    ¬ IsReducible D.form h.vec := by
  rw [not_isReducible_iff]
  intro y hy
  rw [form_apply, ambientForm_apply] at hy
  have hterm : ∀ m ∈ range D.length, (D.excess m : ℤ) *
      ((y : ℕ → ℤ) m * (indicator i j m - (y : ℕ → ℤ) m)) ≤ 0 ∧
      ((y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m) * ((indicator i j (m + 1) - indicator i j m) -
        ((y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m)) ≤ 0 := fun m _ =>
    ⟨mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (mul_sub_nonpos
      (by simp only [indicator]; split_ifs <;> simp)), mul_sub_nonpos (by
      rw [indicator_succ_sub h.1 m]; split_ifs <;> simp)⟩
  simp only [IsInterval.vec, Submodule.coe_sub, Pi.sub_apply] at hy
  have hzero : ∀ m < D.length, (y : ℕ → ℤ) (m + 1) = (y : ℕ → ℤ) m ∨
      (y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m = indicator i j (m + 1) - indicator i j m := by
    intro m hm
    have hle : ∀ k ∈ range D.length, (D.excess k : ℤ) *
        ((y : ℕ → ℤ) k * (indicator i j k - (y : ℕ → ℤ) k)) +
        ((y : ℕ → ℤ) (k + 1) - (y : ℕ → ℤ) k) * ((indicator i j (k + 1) - (y : ℕ → ℤ) (k + 1)) -
          (indicator i j k - (y : ℕ → ℤ) k)) ≤ 0 := fun k hk => by
      have := hterm k hk
      rw [show ∀ a b c d : ℤ, a - b - (c - d) = a - c - (b - d) from fun a b c d => by ring]
      linarith [this.1, this.2]
    have := (sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (sum_nonpos hle) hy) m
      (mem_range.2 hm)
    rw [show ∀ a b c d : ℤ, a - b - (c - d) = a - c - (b - d) from fun a b c d => by ring] at this
    have h0 : ((y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m) * ((indicator i j (m + 1) - indicator i j m) -
        ((y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m)) = 0 := by
      linarith [(hterm m (mem_range.2 hm)).1, (hterm m (mem_range.2 hm)).2]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1).symm
  have hconst : ∀ m < D.length, m + 1 ≠ i → m + 1 ≠ j → (y : ℕ → ℤ) (m + 1) = (y : ℕ → ℤ) m := by
    intro m hm h1 h2
    rcases hzero m hm with h3 | h3
    · exact h3
    · rwa [indicator_succ_sub h.1, if_neg h1, if_neg h2, sub_zero, sub_eq_zero] at h3
  have hi := h.pos
  have hij := h.1
  have hjN := h.2.1
  have hlow : ∀ m < i, (y : ℕ → ℤ) m = 0 := fun m hm =>
    (eq_of_forall_succ_eq (Nat.zero_le m) fun k _ hk => hconst k (by omega) (by omega)
      (by omega)).trans (D.apply_zero y)
  have hmid : ∀ m, i ≤ m → m < j → (y : ℕ → ℤ) m = (y : ℕ → ℤ) i := fun m h1 h2 =>
    eq_of_forall_succ_eq h1 fun k hk hk' => hconst k (by omega) (by omega) (by omega)
  have hhigh : ∀ m, j ≤ m → (y : ℕ → ℤ) m = 0 := fun m hm => by
    rcases le_total D.length m with hN | hN
    · exact D.apply_of_length_le y hN
    · exact (eq_of_forall_succ_eq hN fun k hk hk' => hconst k hk' (by omega) (by omega)).symm.trans
        (D.apply_of_length_le y le_rfl)
  have hyi : (y : ℕ → ℤ) i = 0 ∨ (y : ℕ → ℤ) i = 1 := by
    have h0 := hlow (i - 1) (by omega)
    have := hzero (i - 1) (by omega)
    rw [indicator_succ_sub h.1, if_pos (show i - 1 + 1 = i by omega), if_neg (by omega),
      show i - 1 + 1 = i by omega, h0] at this
    omega
  have hval : ∀ m, (y : ℕ → ℤ) m = (y : ℕ → ℤ) i * indicator i j m := fun m => by
    simp only [indicator]
    split_ifs with hm
    · rw [mul_one, hmid m hm.1 hm.2]
    · rw [mul_zero]
      by_cases hmi : m < i
      · exact hlow m hmi
      · exact hhigh m (by omega)
  rcases hyi with h0 | h0
  · exact Or.inl (Subtype.ext (funext fun m => by simp [hval m, h0]))
  · exact Or.inr (Subtype.ext (funext fun m => by simp [hval m, h0, IsInterval.vec]))

/-- **The irreducible vectors of a sum of linear lattices** are zero and the signed intervals. -/
theorem not_isReducible_iff_interval {x : D.lattice} :
    ¬ IsReducible D.form x ↔ x = 0 ∨ ∃ i j, ∃ h : D.IsInterval i j, x = h.vec ∨ x = -h.vec := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    refine Or.inr ?_
    rcases nonneg_or_nonpos hx with hp | hn
    · obtain ⟨i, j, h, he⟩ := exists_eq_vec_of_nonneg hx hx0 hp
      exact ⟨i, j, h, Or.inl he⟩
    · obtain ⟨i, j, h, he⟩ := exists_eq_vec_of_nonneg (x := -x)
        (by rwa [isReducible_neg_iff]) (neg_ne_zero.2 hx0) fun m => by simpa using hn m
      exact ⟨i, j, h, Or.inr (by rw [← he, neg_neg])⟩
  · rintro (rfl | ⟨i, j, h, rfl | rfl⟩)
    · rw [not_isReducible_iff]
      intro y hy
      refine Or.inl (D.form_self_eq_zero.1 (le_antisymm ?_ (D.form_self_nonneg y)))
      simpa using hy
    · exact h.not_isReducible
    · rw [isReducible_neg_iff]; exact h.not_isReducible

/-- Two intervals meeting in a common end give a cut of their union. -/
theorem IsInterval.vec_add_vec {i k j : ℕ} (h : D.IsInterval i j) (hik : i < k) (hkj : k < j) :
    (h.mono le_rfl hik hkj.le).vec + (h.mono hik.le hkj le_rfl).vec = h.vec := by
  ext m
  simp only [IsInterval.vec, Submodule.coe_add, Pi.add_apply, indicator]
  split_ifs <;> omega

/-- An interval of vertices of norm two has norm two. -/
theorem IsInterval.form_self_of_excess_eq_zero {i j : ℕ} (h : D.IsInterval i j)
    (h0 : ∀ m, i ≤ m → m < j → D.excess m = 0) : D.form h.vec h.vec = 2 := by
  rw [h.form_self, sum_eq_zero fun m hm => by simp [h0 m (mem_Ico.1 hm).1 (mem_Ico.1 hm).2],
    zero_add]

/-- A vector that jumps to `a` at `p`, to `b` at `q` and back to zero at `r` is constant on the
two runs in between. -/
theorem eq_step {y : D.lattice} {p q r : ℕ} (hpq : p < q) (hqr : q < r) (hr : r ≤ D.length)
    (h : ∀ k < D.length, k + 1 ≠ p → k + 1 ≠ q → k + 1 ≠ r →
      (y : ℕ → ℤ) (k + 1) = (y : ℕ → ℤ) k) (m : ℕ) :
    (y : ℕ → ℤ) m = (y : ℕ → ℤ) p * indicator p q m + (y : ℕ → ℤ) q * indicator q r m := by
  simp only [indicator]
  rcases lt_or_ge m p with h1 | h1
  · rw [if_neg (by omega), if_neg (by omega)]
    simpa [D.apply_zero y] using eq_of_forall_succ_eq (y := (y : ℕ → ℤ)) (Nat.zero_le m)
      fun k _ hk => h k (by omega) (by omega) (by omega) (by omega)
  rcases lt_or_ge m q with h2 | h2
  · rw [if_pos ⟨h1, h2⟩, if_neg (by omega)]
    simpa using eq_of_forall_succ_eq (y := (y : ℕ → ℤ)) h1
      fun k hk hk' => h k (by omega) (by omega) (by omega) (by omega)
  rcases lt_or_ge m r with h3 | h3
  · rw [if_neg (show ¬(p ≤ m ∧ m < q) by omega), if_pos ⟨h2, h3⟩]
    simpa using eq_of_forall_succ_eq (y := (y : ℕ → ℤ)) h2
      fun k hk hk' => h k (by omega) (by omega) (by omega) (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]
    rcases le_total D.length m with hN | hN
    · simpa using D.apply_of_length_le y hN
    · have := eq_of_forall_succ_eq (y := (y : ℕ → ℤ)) hN
        fun k hk hk' => h k hk' (by omega) (by omega) (by omega)
      simp [← this, D.apply_of_length_le y le_rfl]

/-- **Breakability of intervals**: an interval is breakable exactly when it contains two vertices
of norm at least three. -/
theorem IsInterval.isBreakable_iff {i j : ℕ} (h : D.IsInterval i j) :
    IsBreakable D.form h.vec ↔
      ∃ p q, i ≤ p ∧ p < q ∧ q < j ∧ 0 < D.excess p ∧ 0 < D.excess q := by
  have hij := h.1
  have hjN := h.2.1
  have hi := h.pos
  constructor
  swap
  · rintro ⟨p, q, hip, hpq, hqj, hp, hq⟩
    have hl := h.mono le_rfl (show i < p + 1 by omega) (show p + 1 ≤ j by omega)
    have hr := h.mono (show i ≤ p + 1 by omega) (show p + 1 < j by omega) le_rfl
    refine ⟨hl.vec, hr.vec, h.vec_add_vec (by omega) (by omega), ?_, ?_, ?_⟩
    · rw [hl.form_self]
      have := single_le_sum (fun m _ => Int.natCast_nonneg (D.excess m))
        (mem_Ico.2 ⟨hip, lt_add_one p⟩)
      omega
    · rw [hr.form_self]
      have := single_le_sum (fun m _ => Int.natCast_nonneg (D.excess m))
        (mem_Ico.2 ⟨(show p + 1 ≤ q by omega), hqj⟩)
      omega
    · rw [hl.form_vec hr, max_eq_right (by omega), min_eq_left (by omega), Ico_self, sum_empty,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      norm_num
  rintro ⟨y, z, hyz, hy, hz, hB⟩
  obtain rfl : z = h.vec - y := eq_sub_of_add_eq' hyz
  rw [form_apply D y, ambientForm_apply, sum_add_distrib] at hB
  simp only [IsInterval.vec, Submodule.coe_sub, Pi.sub_apply,
    show ∀ a b c d : ℤ, a - b - (c - d) = a - c - (b - d) from fun a b c d => by ring,
    indicator_succ_sub h.1] at hB
  set d : ℕ → ℤ := fun m => (y : ℕ → ℤ) (m + 1) - (y : ℕ → ℤ) m with hd
  set t : ℕ → ℤ := fun m => (if m + 1 = i then 1 else 0) - (if m + 1 = j then 1 else 0) with ht
  have hV : ∀ m ∈ range D.length, (D.excess m : ℤ) *
      ((y : ℕ → ℤ) m * (indicator i j m - (y : ℕ → ℤ) m)) ≤ 0 := fun m _ =>
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (mul_sub_nonpos
      (by simp only [indicator]; split_ifs <;> simp))
  have hE : ∀ m ∈ range D.length, d m * (t m - d m) ≤ 0 := fun m _ => mul_sub_nonpos
    (by simp only [ht]; split_ifs <;> simp)
  replace hB : (∑ m ∈ range D.length, (D.excess m : ℤ) *
      ((y : ℕ → ℤ) m * (indicator i j m - (y : ℕ → ℤ) m))) +
      ∑ m ∈ range D.length, d m * (t m - d m) = -1 := hB
  have hVs := sum_nonpos hV
  have hEs := sum_nonpos hE
  have hEne : ∃ e < D.length, d e * (t e - d e) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have hz0 : ∀ k < D.length, k + 1 ≠ i → k + 1 ≠ j → d k = 0 := fun k hk h1 h2 => by
      have := hc k hk
      simp only [ht, h1, h2, if_false] at this
      nlinarith
    have hstep : ∀ m, (y : ℕ → ℤ) m = (y : ℕ → ℤ) i * indicator i j m := fun m => by
      simp only [indicator]
      rcases lt_or_ge m i with h1 | h1
      · rw [if_neg (by omega), mul_zero]
        exact (eq_of_forall_succ_eq (Nat.zero_le m) fun k _ hk => sub_eq_zero.1
          (hz0 k (by omega) (by omega) (by omega))).trans (D.apply_zero y)
      rcases lt_or_ge m j with h2 | h2
      · rw [if_pos ⟨h1, h2⟩, mul_one]
        exact eq_of_forall_succ_eq h1 fun k hk hk' => sub_eq_zero.1
          (hz0 k (by omega) (by omega) (by omega))
      · rw [if_neg (by omega), mul_zero]
        rcases le_total D.length m with hN | hN
        · exact D.apply_of_length_le y hN
        · exact (eq_of_forall_succ_eq hN fun k hk hk' => sub_eq_zero.1
            (hz0 k hk' (by omega) (by omega))).symm.trans (D.apply_of_length_le y le_rfl)
    have hyi : (y : ℕ → ℤ) i = 0 ∨ (y : ℕ → ℤ) i = 1 := by
      have h1 := hc (i - 1) (by omega)
      have h0 : (y : ℕ → ℤ) (i - 1) = 0 := by
        rw [hstep]; simp only [indicator]; rw [if_neg (by omega), mul_zero]
      simp only [hd, ht, show i - 1 + 1 = i by omega, h0, if_true, if_neg (ne_of_lt hij)] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2 <;> omega
    rcases hyi with h0 | h0
    · have : y = 0 := Subtype.ext (funext fun m => by simp [hstep m, h0])
      simp [this] at hy
    · have : y = h.vec := Subtype.ext (funext fun m => by simp [hstep m, h0, IsInterval.vec])
      simp [this] at hz
  obtain ⟨e, he, hene⟩ := hEne
  have hele : d e * (t e - d e) ≤ -1 := by
    have := hE e (mem_range.2 he); omega
  have hsum := add_sum_erase _ (fun m => d m * (t m - d m)) (mem_range.2 he)
  have hrest := sum_nonpos fun m (hm : m ∈ (range D.length).erase e) => hE m (mem_of_mem_erase hm)
  have hV0 := (sum_eq_zero_iff_of_nonpos hV).1 (by omega)
  have hE0 := (sum_eq_zero_iff_of_nonpos fun m (hm : m ∈ (range D.length).erase e) =>
    hE m (mem_of_mem_erase hm)).1 (by omega)
  have hval : d e * (t e - d e) = -1 := by omega
  have hde : d e = 1 ∨ d e = -1 := Int.eq_one_or_neg_one_of_mul_eq_neg_one hval
  have hte : t e = 0 := by
    rcases hde with h1 | h1 <;> rw [h1] at hval <;> omega
  have hek : e + 1 ≠ i ∧ e + 1 ≠ j := by
    simp only [ht] at hte
    split_ifs at hte <;> omega
  -- away from the cut only the two ends of the interval can carry jumps
  have hjump : ∀ k < D.length, k ≠ e → d k = 0 ∨ d k = t k := fun k hk hke => by
    rcases mul_eq_zero.1 (hE0 k (mem_erase.2 ⟨hke, mem_range.2 hk⟩)) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.1 h1).symm
  have hconst : ∀ k < D.length, k + 1 ≠ i → k + 1 ≠ j → k ≠ e →
      (y : ℕ → ℤ) (k + 1) = (y : ℕ → ℤ) k := fun k hk h1 h2 h3 => by
    have := hjump k hk h3
    simp only [hd, ht, h1, h2, if_false] at this
    omega
  -- a run outside the interval on which `y` does not vanish consists of vertices of norm two
  have hout : ∀ m < D.length, ¬(i ≤ m ∧ m < j) → (y : ℕ → ℤ) m ≠ 0 → D.excess m = 0 := by
    intro m hm hmI hm0
    have := hV0 m (mem_range.2 hm)
    simp only [indicator, hmI, if_false, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at this
    rcases this with h1 | h1 | h1
    · exact_mod_cast h1
    all_goals exact absurd h1 hm0
  rcases lt_or_ge (e + 1) i with hcase | hcase
  · have hk : ∀ m, _ := eq_step (y := y) (p := e + 1) hcase hij hjN
      (fun k hk h1 h2 h3 => hconst k hk h2 h3 (by omega))
    set a := (y : ℕ → ℤ) (e + 1) with ha
    set b := (y : ℕ → ℤ) i with hb
    have ha1 : a = 1 ∨ a = -1 := by
      have h0 : (y : ℕ → ℤ) e = 0 := by
        rw [hk e]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      simp only [hd] at hde
      omega
    have hb1 : b - a = 0 ∨ b - a = 1 := by
      have h0 : (y : ℕ → ℤ) (i - 1) = a := by
        rw [hk (i - 1)]; simp only [indicator]; rw [if_pos (by omega), if_neg (by omega)]; ring
      have := hjump (i - 1) (by omega) (by omega)
      simp only [hd, ht, show i - 1 + 1 = i by omega, h0, if_true, if_neg (ne_of_lt hij)] at this
      omega
    have hb2 : b = 0 ∨ b = 1 := by
      have h0 : (y : ℕ → ℤ) (j - 1) = b := by
        rw [hk (j - 1)]; simp only [indicator]; rw [if_neg (by omega), if_pos (by omega)]; ring
      have h1 : (y : ℕ → ℤ) j = 0 := by
        rw [hk j]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      have := hjump (j - 1) (by omega) (by omega)
      simp only [hd, ht, show j - 1 + 1 = j by omega, h0, h1, if_true,
        if_neg (show j ≠ i by omega)] at this
      omega
    have hI : D.IsInterval (e + 1) i := ⟨hcase, by omega, fun m h1 h2 hg => by
      have := y.2 m (Or.inl hg)
      rw [hk m] at this
      simp only [indicator] at this
      rw [if_pos ⟨h1, h2⟩, if_neg (by omega)] at this
      omega⟩
    have hnorm := hI.form_self_of_excess_eq_zero fun m h1 h2 => hout m (by omega) (by omega) (by
      rw [hk m]; simp only [indicator]; rw [if_pos ⟨h1, h2⟩, if_neg (by omega)]; omega)
    rcases hb2 with hb0 | hb0
    · have : y = -hI.vec := Subtype.ext (funext fun m => by
        simp [hk m, hb0, show a = -1 by omega, IsInterval.vec])
      simp [this, hnorm] at hy
    · have : h.vec - y = -hI.vec := Subtype.ext (funext fun m => by
        simp [hk m, hb0, show a = 1 by omega, IsInterval.vec])
      simp [this, hnorm] at hz
  rcases lt_or_ge (e + 1) j with hcase' | hcase'
  · have hk : ∀ m, _ := eq_step (y := y) (q := e + 1) (show i < e + 1 by omega) hcase' hjN
      (fun k hk h1 h2 h3 => hconst k hk h1 h3 (by omega))
    set a := (y : ℕ → ℤ) i with ha
    set b := (y : ℕ → ℤ) (e + 1) with hb
    have ha1 : a = 0 ∨ a = 1 := by
      have h0 : (y : ℕ → ℤ) (i - 1) = 0 := by
        rw [hk (i - 1)]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      have := hjump (i - 1) (by omega) (by omega)
      simp only [hd, ht, show i - 1 + 1 = i by omega, h0, if_true, if_neg (ne_of_lt hij)] at this
      omega
    have hb1 : b = 0 ∨ b = 1 := by
      have h0 : (y : ℕ → ℤ) (j - 1) = b := by
        rw [hk (j - 1)]; simp only [indicator]; rw [if_neg (by omega), if_pos (by omega)]; ring
      have h1 : (y : ℕ → ℤ) j = 0 := by
        rw [hk j]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      have := hjump (j - 1) (by omega) (by omega)
      simp only [hd, ht, show j - 1 + 1 = j by omega, h0, h1, if_true,
        if_neg (show j ≠ i by omega)] at this
      omega
    have hab : b - a = 1 ∨ b - a = -1 := by
      have h0 : (y : ℕ → ℤ) e = a := by
        rw [hk e]; simp only [indicator]; rw [if_pos (by omega), if_neg (by omega)]; ring
      simp only [hd] at hde
      omega
    have hl := h.mono le_rfl (show i < e + 1 by omega) hcase'.le
    have hr := h.mono (show i ≤ e + 1 by omega) hcase' le_rfl
    have hboth : 3 ≤ D.form hl.vec hl.vec ∧ 3 ≤ D.form hr.vec hr.vec := by
      rcases ha1 with h0 | h0
      · have h1 : y = hr.vec := Subtype.ext (funext fun m => by
          simp [hk m, h0, show b = 1 by omega, IsInterval.vec])
        have h2 : h.vec - y = hl.vec := by
          rw [h1, sub_eq_iff_eq_add]; exact (h.vec_add_vec (by omega) hcase').symm
        exact ⟨h2 ▸ hz, h1 ▸ hy⟩
      · have h1 : y = hl.vec := Subtype.ext (funext fun m => by
          simp [hk m, h0, show b = 0 by omega, IsInterval.vec])
        have h2 : h.vec - y = hr.vec := by
          rw [h1, sub_eq_iff_eq_add']; exact (h.vec_add_vec (by omega) hcase').symm
        exact ⟨h1 ▸ hy, h2 ▸ hz⟩
    rw [hl.form_self, hr.form_self] at hboth
    obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ m ∈ Ico i (e + 1), (D.excess m : ℤ)) ≠ 0 by omega)
    obtain ⟨q, hq, hq0⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ m ∈ Ico (e + 1) j, (D.excess m : ℤ)) ≠ 0 by omega)
    rw [mem_Ico] at hp hq
    exact ⟨p, q, hp.1, by omega, hq.2, by omega, by omega⟩
  · have hk : ∀ m, _ := eq_step (y := y) (r := e + 1) hij (show j < e + 1 by omega) (by omega)
      (fun k hk h1 h2 h3 => hconst k hk h1 h2 (by omega))
    set a := (y : ℕ → ℤ) i with ha
    set b := (y : ℕ → ℤ) j with hb
    have ha1 : a = 0 ∨ a = 1 := by
      have h0 : (y : ℕ → ℤ) (i - 1) = 0 := by
        rw [hk (i - 1)]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      have := hjump (i - 1) (by omega) (by omega)
      simp only [hd, ht, show i - 1 + 1 = i by omega, h0, if_true, if_neg (ne_of_lt hij)] at this
      omega
    have hb1 : b = 1 ∨ b = -1 := by
      have h0 : (y : ℕ → ℤ) e = b := by
        rw [hk e]; simp only [indicator]; rw [if_neg (by omega), if_pos (by omega)]; ring
      have h1 : (y : ℕ → ℤ) (e + 1) = 0 := by
        rw [hk (e + 1)]; simp only [indicator]; rw [if_neg (by omega), if_neg (by omega)]; ring
      simp only [hd] at hde
      omega
    have hab : b - a = 0 ∨ b - a = -1 := by
      have h0 : (y : ℕ → ℤ) (j - 1) = a := by
        rw [hk (j - 1)]; simp only [indicator]; rw [if_pos (by omega), if_neg (by omega)]; ring
      have := hjump (j - 1) (by omega) (by omega)
      simp only [hd, ht, show j - 1 + 1 = j by omega, h0, if_true,
        if_neg (show j ≠ i by omega)] at this
      omega
    have hI : D.IsInterval j (e + 1) := ⟨by omega, by omega, fun m h1 h2 hg => by
      have := y.2 m (Or.inl hg)
      rw [hk m] at this
      simp only [indicator] at this
      rw [if_neg (by omega), if_pos ⟨h1, h2⟩] at this
      omega⟩
    have hnorm := hI.form_self_of_excess_eq_zero fun m h1 h2 => hout m (by omega) (by omega) (by
      rw [hk m]; simp only [indicator]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]; omega)
    rcases ha1 with ha0 | ha0
    · have : y = -hI.vec := Subtype.ext (funext fun m => by
        simp [hk m, ha0, show b = -1 by omega, IsInterval.vec])
      simp [this, hnorm] at hy
    · have : h.vec - y = -hI.vec := Subtype.ext (funext fun m => by
        simp [hk m, ha0, show b = 1 by omega, IsInterval.vec])
      simp [this, hnorm] at hz

end LinearLatticeData

end Greene
