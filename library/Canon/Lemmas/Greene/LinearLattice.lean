import Canon.Lemmas.Greene.Lattice
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Pi

/-!
# Sums of linear lattices

A sum of linear lattices is presented on the positions `0, …, length`, some of which, among them
the two ends, are gaps.  The runs between gaps are the vertex bases of the summands; a vertex of
norm `a` has excess `a - 2`.  The norm of a vector is then the excess-weighted sum of the squares
of its coordinates plus the sum of the squares of its successive differences.

## Main definitions

* `Greene.LinearLatticeData`: lengths, excesses and gaps.
* `Greene.LinearLatticeData.lattice`: the vectors, with their pairing `form`.
* `Greene.LinearLatticeData.IsInterval`, `interval`: intervals and their classes.
-/

namespace Greene

open LinearMap (BilinForm)
open Finset

/-- The data of a sum of linear lattices: the number of positions, the excess over `2` of the norm
of the vertex at each position, and the positions that separate the summands. -/
structure LinearLatticeData where
  /-- The last position, a gap. -/
  length : ℕ
  /-- The norm of a vertex less two. -/
  excess : ℕ → ℕ
  /-- The positions at which all vectors vanish. -/
  gap : ℕ → Prop
  gap_zero : gap 0
  gap_length : gap length

namespace LinearLatticeData

variable (D : LinearLatticeData)

/-- The vectors: integer sequences that vanish at every gap and from the last position on. -/
def lattice : Submodule ℤ (ℕ → ℤ) where
  carrier := {x | ∀ m, D.gap m ∨ D.length ≤ m → x m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy m hm => by simp [hx m hm, hy m hm]
  smul_mem' := fun c x hx m hm => by simp [hx m hm]

/-- The pairing on all sequences: excess-weighted products of the coordinates plus products of
successive differences. -/
def ambientForm : BilinForm ℤ (ℕ → ℤ) :=
  LinearMap.mk₂ ℤ
    (fun x y => ∑ m ∈ range D.length,
      ((D.excess m : ℤ) * (x m * y m) + (x (m + 1) - x m) * (y (m + 1) - y m)))
    (fun x x' y => by
      simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun m _ => by ring)
    (fun x y y' => by
      simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun m _ => by ring)

/-- The pairing of a sum of linear lattices. -/
def form : BilinForm ℤ D.lattice :=
  (D.ambientForm).restrict D.lattice

/-- The defining sum of the ambient pairing. -/
theorem ambientForm_apply (x y : ℕ → ℤ) :
    D.ambientForm x y = ∑ m ∈ range D.length,
      ((D.excess m : ℤ) * (x m * y m) + (x (m + 1) - x m) * (y (m + 1) - y m)) := rfl

/-- The pairing of the lattice is that of the ambient sequences. -/
theorem form_apply (x y : D.lattice) : D.form x y = D.ambientForm x y := rfl

/-- The pairing is symmetric. -/
theorem form_comm (x y : D.lattice) : D.form x y = D.form y x := by
  simp only [form_apply, ambientForm_apply]
  exact sum_congr rfl fun m _ => by ring

/-- A vector vanishes at position `0`. -/
theorem apply_zero (x : D.lattice) : (x : ℕ → ℤ) 0 = 0 := x.2 0 (Or.inl D.gap_zero)

/-- A vector vanishes from the last position on. -/
theorem apply_of_length_le (x : D.lattice) {m : ℕ} (hm : D.length ≤ m) : (x : ℕ → ℤ) m = 0 :=
  x.2 m (Or.inr hm)

/-- Norms are non-negative. -/
theorem form_self_nonneg (x : D.lattice) : 0 ≤ D.form x x := by
  simp only [form_apply, ambientForm_apply]
  exact sum_nonneg fun m _ => add_nonneg
    (mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- The pairing is positive definite. -/
theorem form_self_eq_zero {x : D.lattice} : D.form x x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  simp only [form_apply, ambientForm_apply] at h
  have h' := (sum_eq_zero_iff_of_nonneg fun m _ => add_nonneg
    (mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)).1 h
  suffices hzero : ∀ m, (x : ℕ → ℤ) m = 0 by
    ext m; simpa using hzero m
  intro m
  induction m with
  | zero => exact D.apply_zero x
  | succ m ih =>
    by_cases hm : D.length ≤ m + 1
    · exact D.apply_of_length_le x hm
    · have hm' := h' m (mem_range.2 (by omega))
      simpa [ih] using hm'

/-- The sequence that is one on `[i, j)` and zero elsewhere. -/
def indicator (i j : ℕ) : ℕ → ℤ := fun m => if i ≤ m ∧ m < j then 1 else 0

/-- The successive difference of an interval: `+1` on entering, `-1` on leaving. -/
theorem indicator_succ_sub {i j : ℕ} (hij : i < j) (m : ℕ) :
    indicator i j (m + 1) - indicator i j m =
      (if m + 1 = i then 1 else 0) - (if m + 1 = j then 1 else 0) := by
  simp only [indicator]; split_ifs <;> omega

/-- A non-empty run of vertices without a gap. -/
def IsInterval (i j : ℕ) : Prop :=
  i < j ∧ j ≤ D.length ∧ ∀ m, i ≤ m → m < j → ¬ D.gap m

variable {D}

/-- Intervals start after position `0`. -/
theorem IsInterval.pos {i j : ℕ} (h : D.IsInterval i j) : 0 < i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact absurd D.gap_zero (h.2.2 0 le_rfl h.1)
  · exact hi

/-- The indicator of an interval is a vector of the lattice. -/
theorem IsInterval.indicator_mem {i j : ℕ} (h : D.IsInterval i j) :
    indicator i j ∈ D.lattice := by
  intro m hm
  simp only [indicator, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
  intro him
  rcases hm with hm | hm
  · exact Nat.le_of_not_lt fun hmj => h.2.2 m him hmj hm
  · exact h.2.1.trans hm

/-- The class of an interval. -/
def IsInterval.vec {i j : ℕ} (h : D.IsInterval i j) : D.lattice :=
  ⟨indicator i j, h.indicator_mem⟩

/-- **The pairing of two intervals**: the excesses of the common vertices, plus one for each
common end, less one for each pair of ends that meet. -/
theorem IsInterval.form_vec {i j k l : ℕ} (h : D.IsInterval i j) (h' : D.IsInterval k l) :
    D.form h.vec h'.vec = (∑ m ∈ Ico (max i k) (min j l), (D.excess m : ℤ)) +
      (if i = k then 1 else 0) + (if j = l then 1 else 0) -
        (if i = l then 1 else 0) - (if j = k then 1 else 0) := by
  have hi := h.pos
  have hk := h'.pos
  have hjN := h.2.1
  have hlN := h'.2.1
  have hij := h.1
  have hkl := h'.1
  rw [form_apply, ambientForm_apply, sum_add_distrib]
  have h1 : (∑ m ∈ range D.length, (D.excess m : ℤ) * (indicator i j m * indicator k l m)) =
      ∑ m ∈ Ico (max i k) (min j l), (D.excess m : ℤ) := by
    rw [← sum_filter_add_sum_filter_not (range D.length) (fun m => m ∈ Ico (max i k) (min j l))]
    have hf : (range D.length).filter (fun m => m ∈ Ico (max i k) (min j l)) =
        Ico (max i k) (min j l) := by
      ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hf, sum_eq_zero (s := (range D.length).filter _), add_zero]
    · refine sum_congr rfl fun m hm => ?_
      simp only [mem_Ico] at hm
      simp only [indicator]; split_ifs <;> simp <;> omega
    · intro m hm
      simp only [mem_filter, mem_range, mem_Ico] at hm
      simp only [indicator]; split_ifs <;> simp <;> omega
  have h2 : ∀ a b : ℕ, 0 < a → a ≤ D.length → 0 < b → b ≤ D.length →
      (∑ m ∈ range D.length,
        (if m + 1 = a then (1 : ℤ) else 0) * (if m + 1 = b then (1 : ℤ) else 0)) =
      if a = b then 1 else 0 := by
    intro a b ha haN hb hbN
    rw [sum_eq_single (a - 1)]
    · split_ifs <;> simp <;> omega
    · intro m _ hm; split_ifs <;> simp <;> omega
    · intro hm; simp only [mem_range] at hm; omega
  simp only [IsInterval.vec]
  rw [h1]
  simp only [indicator_succ_sub hij, indicator_succ_sub hkl, sub_mul, mul_sub,
    sum_sub_distrib]
  rw [h2 i k hi (by omega) hk (by omega), h2 i l hi (by omega) (by omega) hlN,
    h2 j k (by omega) hjN hk (by omega), h2 j l (by omega) hjN (by omega) hlN]
  ring

/-- The norm of an interval is two plus the excesses of its vertices. -/
theorem IsInterval.form_self {i j : ℕ} (h : D.IsInterval i j) :
    D.form h.vec h.vec = (∑ m ∈ Ico i j, (D.excess m : ℤ)) + 2 := by
  have := h.1
  rw [h.form_vec h, max_self, min_self, if_pos rfl, if_pos rfl, if_neg (by omega),
    if_neg (by omega)]
  ring

/-- The class of an interval is not zero. -/
theorem IsInterval.vec_ne_zero {i j : ℕ} (h : D.IsInterval i j) : h.vec ≠ 0 := by
  intro h0
  have := congrArg (fun x : D.lattice => (x : ℕ → ℤ) i) h0
  simp [IsInterval.vec, indicator, h.1] at this

end LinearLatticeData

end Greene
