/-
Configurations of integer vectors whose Gram graph is a union of paths.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configurations of vectors along paths

A configuration is a table of integers `v r k` with a finite set `R` of rows and a finite set `C`
of as many columns, such that every row has square at least two, two rows have product `0` or
`-1`, and the product is `0` unless the rows have consecutive numbers.  Its Gram matrix is
positive definite, so every integer vector `w` on the columns is a rational combination of the
rows.  If `λ G - δ δᵀ` is positive definite for the products `δ` of `w` with the rows, then the
square of `w` is less than `λ`; all facts on the supports of the columns come from this remark.

## Main results

* `Knot.SliceRibbon.Lisca.IsConfig.sq_lt`: the remark above.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The product of two rows over a set of columns. -/
def ip (v : ℕ → ℕ → ℤ) (C : Finset ℕ) (r s : ℕ) : ℤ :=
  ∑ k ∈ C, v r k * v s k

/-- The product of rows is symmetric. -/
theorem ip_comm (v : ℕ → ℕ → ℤ) (C : Finset ℕ) (r s : ℕ) : ip v C r s = ip v C s r :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- As many rows as columns, rows of square at least two, products `0` or `-1`, and `0` away
from consecutive numbers. -/
structure IsConfig (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop where
  /-- There are as many columns as rows. -/
  card_eq : R.card = C.card
  /-- Every row has square at least two. -/
  two_le : ∀ r ∈ R, 2 ≤ ip v C r r
  /-- Rows with numbers that are not consecutive are orthogonal. -/
  ip_eq_zero : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → r + 1 ≠ s → s + 1 ≠ r → ip v C r s = 0
  /-- Rows with consecutive numbers have product `0` or `-1`. -/
  ip_succ : ∀ r ∈ R, r + 1 ∈ R → ip v C r (r + 1) = 0 ∨ ip v C r (r + 1) = -1

/-- The rows `r` and `r + 1` are neighbours on a path. -/
def Link (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ R ∧ r + 1 ∈ R ∧ ip v C r (r + 1) = -1

/-- The row `r` is an end of its path, possibly the only row of it. -/
def IsEnd (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ R ∧ ∀ q, q + 1 = r → Link v R C q → ¬ Link v R C r

/-- The rows `u` and `w` lie on one path. -/
def SamePath (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (u w : ℕ) : Prop :=
  ∀ g, min u w ≤ g → g < max u w → Link v R C g

/-- A symmetric matrix that is weakly diagonally dominant, and strictly so somewhere in every
nonempty set of indices closed under its nonzero entries, is positive definite. -/
theorem quad_pos {M : ℕ → ℕ → ℚ} (hsymm : ∀ r ∈ R, ∀ s ∈ R, M r s = M s r)
    (hdom : ∀ r ∈ R, ∑ s ∈ R.erase r, |M r s| ≤ M r r)
    (hstrict : ∀ T ⊆ R, T.Nonempty → (∀ r ∈ T, ∀ s ∈ R, r ≠ s → M r s ≠ 0 → s ∈ T) →
      ∃ r ∈ T, ∑ s ∈ R.erase r, |M r s| < M r r)
    {x : ℕ → ℚ} (hx : ∃ r ∈ R, x r ≠ 0) :
    0 < ∑ r ∈ R, ∑ s ∈ R, x r * M r s * x s := by
  set slack : ℕ → ℚ := fun r => M r r - ∑ s ∈ R.erase r, |M r s| with hslack
  have hlb : ∑ r ∈ R, slack r * x r ^ 2 +
      ∑ r ∈ R, ∑ s ∈ R.erase r, |M r s| * ((|x r| - |x s|) ^ 2 / 2) ≤
      ∑ r ∈ R, ∑ s ∈ R, x r * M r s * x s := by
    have hswap : ∑ r ∈ R, ∑ s ∈ R.erase r, |M r s| * x s ^ 2 =
        ∑ r ∈ R, ∑ s ∈ R.erase r, |M r s| * x r ^ 2 := by
      rw [Finset.sum_comm' (t' := R) (s' := fun r => R.erase r)
        (by intro a b; simp only [mem_erase, ne_eq]; tauto)]
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      rw [hsymm s (mem_of_mem_erase hs) r hr]
    calc ∑ r ∈ R, slack r * x r ^ 2 +
        ∑ r ∈ R, ∑ s ∈ R.erase r, |M r s| * ((|x r| - |x s|) ^ 2 / 2)
        = ∑ r ∈ R, (M r r * x r ^ 2 - ∑ s ∈ R.erase r, |M r s| * (|x r| * |x s|)) := by
          have e : ∀ r s, |M r s| * ((|x r| - |x s|) ^ 2 / 2) =
              (|M r s| * x r ^ 2 + |M r s| * x s ^ 2) / 2 - |M r s| * (|x r| * |x s|) := fun r s =>
            by rw [← sq_abs (x r), ← sq_abs (x s)]; ring
          simp only [e, hslack, sub_mul, sum_mul, sum_sub_distrib, ← Finset.sum_div,
            sum_add_distrib, hswap]
          ring
      _ ≤ ∑ r ∈ R, ∑ s ∈ R, x r * M r s * x s := by
          refine sum_le_sum fun r hr => ?_
          rw [← add_sum_erase R _ hr, show x r * M r r * x r = M r r * x r ^ 2 by ring]
          have : ∀ s ∈ R.erase r, -(|M r s| * (|x r| * |x s|)) ≤ x r * M r s * x s := by
            intro s _
            rw [← abs_mul, ← abs_mul]
            exact le_of_eq_of_le (by congr 2; ring) (neg_abs_le _)
          have := sum_le_sum this
          rw [sum_neg_distrib] at this
          linarith
  have hnn1 : ∀ r ∈ R, 0 ≤ slack r * x r ^ 2 := fun r hr =>
    mul_nonneg (sub_nonneg.2 (hdom r hr)) (sq_nonneg _)
  have hnn2 : ∀ r ∈ R, 0 ≤ ∑ s ∈ R.erase r, |M r s| * ((|x r| - |x s|) ^ 2 / 2) := fun r _ =>
    sum_nonneg fun s _ => by positivity
  by_contra hle
  have h1 : ∀ r ∈ R, slack r * x r ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg hnn1).1 (by linarith [sum_nonneg hnn1, sum_nonneg hnn2])
  have h2 : ∀ r ∈ R, ∑ s ∈ R.erase r, |M r s| * ((|x r| - |x s|) ^ 2 / 2) = 0 :=
    (sum_eq_zero_iff_of_nonneg hnn2).1 (by linarith [sum_nonneg hnn1, sum_nonneg hnn2])
  obtain ⟨r₀, hr₀, hx₀⟩ := hx
  obtain ⟨r, hr, hlt⟩ := hstrict (R.filter fun r => x r ≠ 0) (filter_subset _ _)
    ⟨r₀, mem_filter.2 ⟨hr₀, hx₀⟩⟩ (by
      intro r hr s hs hrs hM
      rw [mem_filter] at hr ⊢
      refine ⟨hs, fun h0 => hr.2 ?_⟩
      have := (sum_eq_zero_iff_of_nonneg fun s _ => by positivity).1 (h2 r hr.1) s
        (mem_erase.2 ⟨hrs.symm, hs⟩)
      simpa [hM, h0] using this)
  rw [mem_filter] at hr
  exact (mul_pos (sub_pos.2 hlt) (by positivity [hr.2])).ne' (h1 r hr.1)

namespace IsConfig

variable (h : IsConfig v R C)
include h

/-- The product of two different rows is `-1` on neighbours and `0` otherwise. -/
theorem ip_cases {r s : ℕ} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) :
    ip v C r s = 0 ∨ ip v C r s = -1 ∧
      (s = r + 1 ∧ Link v R C r ∨ r = s + 1 ∧ Link v R C s) := by
  by_cases h1 : r + 1 = s
  · subst h1
    exact (h.ip_succ r hr hs).imp_right fun e => ⟨e, .inl ⟨rfl, hr, hs, e⟩⟩
  by_cases h2 : s + 1 = r
  · subst h2
    rw [ip_comm]
    exact (h.ip_succ s hs hr).imp_right fun e => ⟨e, .inr ⟨rfl, hs, hr, e⟩⟩
  exact .inl (h.ip_eq_zero r hr s hs hrs h1 h2)

/-- A product of different rows that is not zero comes from neighbours. -/
theorem link_of_ip_ne {r s : ℕ} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) (hne : ip v C r s ≠ 0) :
    ip v C r s = -1 ∧ (s = r + 1 ∧ Link v R C r ∨ r = s + 1 ∧ Link v R C s) :=
  (h.ip_cases hr hs hrs).resolve_left hne

/-- A row has at most the two neighbours beside it. -/
theorem sum_abs_ip_le {r : ℕ} (hr : r ∈ R) :
    ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| ≤ 2 := by
  have hsub : (R.erase r).filter (fun s => ip v C r s ≠ 0) ⊆ {r + 1, r - 1} := by
    intro s hs
    rw [mem_filter, mem_erase] at hs
    rcases (h.link_of_ip_ne hr hs.1.2 hs.1.1.symm hs.2).2 with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  calc ∑ s ∈ R.erase r, |(ip v C r s : ℚ)|
      = ∑ s ∈ (R.erase r).filter (fun s => ip v C r s ≠ 0), |(ip v C r s : ℚ)| :=
        (sum_filter_of_ne (p := fun s => ip v C r s ≠ 0) fun s _ hs => by simpa using hs).symm
    _ ≤ ∑ _s ∈ (R.erase r).filter (fun s => ip v C r s ≠ 0), (1 : ℚ) := by
        refine sum_le_sum fun s hs => ?_
        rw [mem_filter, mem_erase] at hs
        rw [(h.link_of_ip_ne hr hs.1.2 hs.1.1.symm hs.2).1]
        norm_num
    _ ≤ 2 := by
        rw [sum_const, nsmul_one]
        exact_mod_cast (card_le_card hsub).trans Finset.card_le_two

/-- The top row of a set closed under neighbours has no neighbour above, and the bottom row none
below; so the off-diagonal sum at such a row is at most one. -/
theorem sum_abs_ip_le_one {r : ℕ} (hr : r ∈ R) (hend : IsEnd v R C r) :
    ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| ≤ 1 := by
  have hcard : ((R.erase r).filter fun s => ip v C r s ≠ 0).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter, mem_erase] at ha hb
    obtain ⟨-, A⟩ := h.link_of_ip_ne hr ha.1.2 ha.1.1.symm ha.2
    obtain ⟨-, B⟩ := h.link_of_ip_ne hr hb.1.2 hb.1.1.symm hb.2
    rcases A with ⟨rfl, la⟩ | ⟨ea, la⟩ <;> rcases B with ⟨rfl, lb⟩ | ⟨eb, lb⟩
    · rfl
    · exact absurd la (hend.2 b eb.symm lb)
    · exact absurd lb (hend.2 a ea.symm la)
    · omega
  calc ∑ s ∈ R.erase r, |(ip v C r s : ℚ)|
      = ∑ s ∈ (R.erase r).filter (fun s => ip v C r s ≠ 0), |(ip v C r s : ℚ)| :=
        (sum_filter_of_ne (p := fun s => ip v C r s ≠ 0) fun s _ hs => by simpa using hs).symm
    _ ≤ ∑ _s ∈ (R.erase r).filter (fun s => ip v C r s ≠ 0), (1 : ℚ) := by
        refine sum_le_sum fun s hs => ?_
        rw [mem_filter, mem_erase] at hs
        rw [(h.link_of_ip_ne hr hs.1.2 hs.1.1.symm hs.2).1]
        norm_num
    _ ≤ 1 := by
        rw [sum_const, nsmul_one]
        exact_mod_cast hcard

omit h in
/-- Every nonempty set of rows that is closed under neighbours contains an end at its top. -/
theorem isEnd_max {T : Finset ℕ} (hT : T ⊆ R) (hne : T.Nonempty)
    (hcl : ∀ r ∈ T, Link v R C r → r + 1 ∈ T) :
    IsEnd v R C (T.max' hne) ∧ ¬ Link v R C (T.max' hne) := by
  have hm := T.max'_mem hne
  have : ¬ Link v R C (T.max' hne) := fun hl => by
    have := T.le_max' _ (hcl _ hm hl)
    omega
  exact ⟨⟨hT hm, fun _ _ _ => this⟩, this⟩

/-- The Gram matrix of a configuration is positive definite. -/
theorem gram_pos {x : ℕ → ℚ} (hx : ∃ r ∈ R, x r ≠ 0) :
    0 < ∑ r ∈ R, ∑ s ∈ R, x r * (ip v C r s : ℚ) * x s := by
  refine quad_pos (fun r _ s _ => by rw [ip_comm]) (fun r hr => ?_) (fun T hT hne hcl => ?_) hx
  · have : (2 : ℚ) ≤ ip v C r r := by exact_mod_cast h.two_le r hr
    linarith [h.sum_abs_ip_le hr]
  · obtain ⟨he, -⟩ := isEnd_max (v := v) (C := C) hT hne fun r hr hl =>
      hcl r hr (r + 1) hl.2.1 (by omega) (by rw [hl.2.2]; norm_num)
    have : (2 : ℚ) ≤ ip v C (T.max' hne) (T.max' hne) := by exact_mod_cast h.two_le _ he.1
    exact ⟨_, T.max'_mem hne, by linarith [h.sum_abs_ip_le_one he.1 he]⟩

/-- Every integer vector on the columns is a rational combination of the rows. -/
theorem exists_comb (w : ℕ → ℤ) :
    ∃ x : ℕ → ℚ, ∀ k ∈ C, ∑ r ∈ R, x r * (v r k : ℚ) = w k := by
  classical
  let L : (R → ℚ) →ₗ[ℚ] (C → ℚ) :=
    { toFun := fun x k => ∑ r : R, x r * (v r k : ℚ)
      map_add' := fun x y => by ext k; simp [add_mul, sum_add_distrib]
      map_smul' := fun a x => by ext k; simp [mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    let y : ℕ → ℚ := fun r => if hr : r ∈ R then x ⟨r, hr⟩ else 0
    have hy : ∃ r ∈ R, y r ≠ 0 := by
      obtain ⟨⟨r, hr⟩, hne⟩ := Function.ne_iff.1 hne
      exact ⟨r, hr, by simpa [y, dif_pos hr] using hne⟩
    have hzero : ∀ k ∈ C, ∑ r ∈ R, y r * (v r k : ℚ) = 0 := by
      intro k hk
      rw [← sum_coe_sort R]
      simpa [y, L] using congrFun hx ⟨k, hk⟩
    refine (h.gram_pos hy).ne' ?_
    calc ∑ r ∈ R, ∑ s ∈ R, y r * (ip v C r s : ℚ) * y s
        = ∑ r ∈ R, ∑ s ∈ R, ∑ k ∈ C, (y r * v r k) * (y s * v s k) := by
          refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [ip, Int.cast_sum, mul_sum, sum_mul]
          exact sum_congr rfl fun k _ => by push_cast; ring
      _ = ∑ r ∈ R, ∑ k ∈ C, ∑ s ∈ R, (y r * v r k) * (y s * v s k) :=
          sum_congr rfl fun r _ => sum_comm
      _ = 0 := sum_eq_zero fun r _ => sum_eq_zero fun k hk => by
          rw [← mul_sum, hzero k hk, mul_zero]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [h.card_eq])).1 hinj
  obtain ⟨x, hx⟩ := hsurj fun k => (w k : ℚ)
  refine ⟨fun r => if hr : r ∈ R then x ⟨r, hr⟩ else 0, fun k hk => ?_⟩
  rw [← sum_coe_sort R]
  simpa [L] using congrFun hx ⟨k, hk⟩

/-- **The basic remark.**  A nonzero vector has square less than `lam` as soon as `lam G - δ δᵀ`
is positive definite, `δ` being its products with the rows. -/
theorem sq_lt (w : ℕ → ℤ) (lam : ℤ) (hw : ∃ k ∈ C, w k ≠ 0)
    (hpd : ∀ x : ℕ → ℚ, (∃ r ∈ R, x r ≠ 0) → 0 < ∑ r ∈ R, ∑ s ∈ R, x r *
      ((lam : ℚ) * ip v C r s -
        (∑ k ∈ C, (w k : ℚ) * v r k) * ∑ k ∈ C, (w k : ℚ) * v s k) * x s) :
    ∑ k ∈ C, w k ^ 2 < lam := by
  obtain ⟨x, hx⟩ := h.exists_comb w
  obtain ⟨k₀, hk₀, hw₀⟩ := hw
  have hne : ∃ r ∈ R, x r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hx k₀ hk₀
    rw [sum_eq_zero fun r hr => by rw [hcon r hr, zero_mul]] at this
    exact hw₀ (by exact_mod_cast this.symm)
  set N : ℚ := ∑ k ∈ C, (w k : ℚ) ^ 2 with hN
  have hd : ∑ r ∈ R, x r * (∑ k ∈ C, (w k : ℚ) * v r k) = N := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    calc ∑ r ∈ R, x r * ((w k : ℚ) * v r k) = (w k : ℚ) * ∑ r ∈ R, x r * v r k := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ = _ := by rw [hx k hk, sq]
  have hG : ∑ r ∈ R, ∑ s ∈ R, x r * (ip v C r s : ℚ) * x s = N := by
    calc ∑ r ∈ R, ∑ s ∈ R, x r * (ip v C r s : ℚ) * x s
        = ∑ r ∈ R, ∑ s ∈ R, ∑ k ∈ C, (x r * v r k) * (x s * v s k) := by
          refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [ip, Int.cast_sum, mul_sum, sum_mul]
          exact sum_congr rfl fun k _ => by push_cast; ring
      _ = ∑ k ∈ C, (∑ r ∈ R, x r * v r k) * ∑ s ∈ R, x s * v s k := by
          simp only [sum_mul_sum]
          exact (sum_congr rfl fun r _ => sum_comm).trans sum_comm
      _ = N := sum_congr rfl fun k hk => by rw [hx k hk, sq]
  have hmain := hpd x hne
  have hexp : ∑ r ∈ R, ∑ s ∈ R, x r * ((lam : ℚ) * ip v C r s -
      (∑ k ∈ C, (w k : ℚ) * v r k) * ∑ k ∈ C, (w k : ℚ) * v s k) * x s =
      lam * N - N * N := by
    generalize hdl : (fun r => ∑ k ∈ C, (w k : ℚ) * v r k) = d
    have e : ∀ r, ∑ k ∈ C, (w k : ℚ) * v r k = d r := fun r => congrFun hdl r
    simp only [e] at hd ⊢
    calc ∑ r ∈ R, ∑ s ∈ R, x r * ((lam : ℚ) * ip v C r s - d r * d s) * x s
        = lam * (∑ r ∈ R, ∑ s ∈ R, x r * (ip v C r s : ℚ) * x s) -
            (∑ r ∈ R, x r * d r) * ∑ s ∈ R, x s * d s := by
          rw [sum_mul_sum, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun s _ => by ring
      _ = _ := by rw [hG, hd]
  rw [hexp] at hmain
  have hpos : (0 : ℚ) ≤ N := sum_nonneg fun k _ => sq_nonneg _
  have : N < lam := by nlinarith
  rw [hN] at this
  exact_mod_cast this

/-- A vector orthogonal to every row is zero. -/
theorem eq_zero_of_ip {w : ℕ → ℤ} (hw : ∀ r ∈ R, ∑ k ∈ C, w k * v r k = 0) :
    ∀ k ∈ C, w k = 0 := by
  by_contra hcon
  push Not at hcon
  have hlt := h.sq_lt w 1 hcon fun x hx => by
    have hcast : ∀ r ∈ R, ∑ k ∈ C, (w k : ℚ) * v r k = 0 := fun r hr => by exact_mod_cast hw r hr
    refine lt_of_lt_of_eq (h.gram_pos hx) (sum_congr rfl fun r hr => sum_congr rfl fun s _ => ?_)
    rw [hcast r hr]
    norm_num
  obtain ⟨k, hk, hne⟩ := hcon
  have h1 : w k ^ 2 ≤ ∑ k ∈ C, w k ^ 2 := single_le_sum (fun j _ => sq_nonneg (w j)) hk
  nlinarith [Int.one_le_abs hne, sq_abs (w k)]

end IsConfig

end Knot.SliceRibbon.Lisca
