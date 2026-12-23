/-
Columns of a configuration with few entries, and the removal of rows and columns.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Ends

/-!
# Columns with few entries

A single column is the vector `eₖ`; its products with the rows are its entries.  So the bounds of
`Canon.Lemmas.Knot.SliceRibbon.Lisca.Ends` restrict the rows at a column with at most three
entries.  Removing as many rows as columns gives a configuration again when the products of the
remaining rows do not change.

## Main results

* `Knot.SliceRibbon.Lisca.IsConfig.col_single`, `col_neighbours`, `col_pair`, `col_triple`.
* `Knot.SliceRibbon.Lisca.IsConfig.restrict`: removal of rows and columns.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The rows with an entry in the column `k`. -/
def supp (v : ℕ → ℕ → ℤ) (R : Finset ℕ) (k : ℕ) : Finset ℕ :=
  R.filter fun r => v r k ≠ 0

/-- Membership in the support of a column. -/
@[simp] theorem mem_supp {k r : ℕ} : r ∈ supp v R k ↔ r ∈ R ∧ v r k ≠ 0 :=
  mem_filter

/-- The products of a row with the vector of a column. -/
theorem dot_pi_single {k : ℕ} (hk : k ∈ C) (r : ℕ) :
    dot v C (fun j => if j = k then 1 else 0) r = v r k := by
  simp [dot, hk]

/-- An entry off the support vanishes. -/
theorem eq_zero_of_notMem_supp {k r : ℕ} (hr : r ∈ R) (h : r ∉ supp v R k) : v r k = 0 := by
  simpa [hr] using h

/-- The product over all columns but one. -/
theorem ip_erase {k : ℕ} (hk : k ∈ C) (r s : ℕ) :
    ip v (C.erase k) r s = ip v C r s - v r k * v s k :=
  sum_erase_eq_sub hk

/-- A row of square two has, beside a given entry, exactly one further entry, both units. -/
theorem exists_other_of_ip_two {r k : ℕ} (hk : k ∈ C) (h2 : ip v C r r = 2) (hne : v r k ≠ 0) :
    v r k * v r k = 1 ∧ ∃ j ∈ C, j ≠ k ∧ v r j * v r j = 1 ∧
      ∀ l ∈ C, l ≠ k → l ≠ j → v r l = 0 := by
  have hsplit := ip_erase (v := v) hk r r
  have hnn : 0 ≤ ip v (C.erase k) r r := sum_nonneg fun j _ => mul_self_nonneg _
  have hk1 : v r k * v r k = 1 := by
    have : -1 ≤ v r k ∧ v r k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (show v r k = 1 ∨ v r k = -1 by omega) with e | e <;> simp [e]
  refine ⟨hk1, ?_⟩
  have hone : ip v (C.erase k) r r = 1 := by omega
  obtain ⟨j, hj, hjne⟩ : ∃ j ∈ C.erase k, v r j * v r j ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← ip]; omega)
  have hsplit' := ip_erase (v := v) hj r r
  have hnn' : 0 ≤ ip v ((C.erase k).erase j) r r := sum_nonneg fun l _ => mul_self_nonneg _
  have hj1 : v r j * v r j = 1 := by
    have := mul_self_nonneg (v r j)
    omega
  refine ⟨j, mem_of_mem_erase hj, (mem_erase.1 hj).1, hj1, fun l hl hlk hlj => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (v r l)).1
    (show ip v ((C.erase k).erase j) r r = 0 by omega) l
    (mem_erase.2 ⟨hlj, mem_erase.2 ⟨hlk, hl⟩⟩)
  exact mul_self_eq_zero.1 this

/-- Two units are equal or opposite, so their product is a unit. -/
theorem sq_eq_one_of_mul {a : ℤ} (ha : a * a = 1) : a ^ 2 = 1 := by rw [sq, ha]

/-- A path from `u` to `x` and one from `x` to `w` give one from `u` to `w`. -/
theorem SamePath.trans {u x w : ℕ} (h1 : SamePath v R C u x) (h2 : SamePath v R C x w) :
    SamePath v R C u w := fun g hg1 hg2 => by
  by_cases c : min u x ≤ g ∧ g < max u x
  · exact h1 g c.1 c.2
  · exact h2 g (by omega) (by omega)

/-- Being on one path is symmetric. -/
theorem SamePath.symm {u w : ℕ} (h : SamePath v R C u w) : SamePath v R C w u := fun g h1 h2 =>
  h g (min_comm u w ▸ h1) (max_comm u w ▸ h2)

/-- Two neighbours are on one path. -/
theorem samePath_of_link {u : ℕ} (h : Link v R C u) : SamePath v R C u (u + 1) := fun g h1 h2 => by
  obtain rfl : g = u := by omega
  exact h

/-- The rows `r` and `s` are neighbours. -/
def Adj (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (r s : ℕ) : Prop :=
  s = r + 1 ∧ Link v R C r ∨ r = s + 1 ∧ Link v R C s

/-- Being neighbours is symmetric. -/
theorem Adj.symm {r s : ℕ} (h : Adj v R C r s) : Adj v R C s r := Or.symm h

/-- Neighbours are rows, on one path, with product `-1`. -/
theorem Adj.spec {r s : ℕ} (h : Adj v R C r s) :
    r ∈ R ∧ s ∈ R ∧ r ≠ s ∧ ip v C r s = -1 ∧ SamePath v R C r s := by
  rcases h with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · exact ⟨hl.1, hl.2.1, by omega, hl.2.2, samePath_of_link hl⟩
  · exact ⟨hl.2.1, hl.1, by omega, by rw [ip_comm]; exact hl.2.2, (samePath_of_link hl).symm⟩

/-- An end has at most one neighbour. -/
theorem IsEnd.adj_unique {r a b : ℕ} (he : IsEnd v R C r) (ha : Adj v R C r a)
    (hb : Adj v R C r b) : a = b := by
  rcases ha with ⟨rfl, la⟩ | ⟨ea, la⟩ <;> rcases hb with ⟨rfl, lb⟩ | ⟨eb, lb⟩
  · rfl
  · exact absurd la (he.2 b eb.symm lb)
  · exact absurd lb (he.2 a ea.symm la)
  · omega

/-- A row with at most one neighbour is an end. -/
theorem isEnd_of_adj_unique {r : ℕ} (hr : r ∈ R)
    (h : ∀ a b, Adj v R C r a → Adj v R C r b → a = b) : IsEnd v R C r :=
  ⟨hr, fun q hq hl hl' => by
    have := h q (r + 1) (.inr ⟨hq.symm, hl⟩) (.inl ⟨rfl, hl'⟩)
    omega⟩

namespace IsConfig

variable (h : IsConfig v R C)
include h

/-- A product that is not zero comes from neighbours. -/
theorem adj_of_ip_ne {r s : ℕ} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) (hne : ip v C r s ≠ 0) :
    Adj v R C r s :=
  (h.link_of_ip_ne hr hs hrs hne).2

/-- Rows that are not neighbours are orthogonal. -/
theorem ip_eq_zero_of_not_adj {r s : ℕ} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s)
    (hn : ¬ Adj v R C r s) : ip v C r s = 0 :=
  not_not.1 fun hne => hn (h.adj_of_ip_ne hr hs hrs hne)

/-- Every column has an entry. -/
theorem supp_nonempty {k : ℕ} (hk : k ∈ C) : (supp v R k).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have := h.eq_zero_of_ip (w := fun j => if j = k then 1 else 0) (fun r hr => by
    have := dot_pi_single (v := v) hk r
    rw [dot] at this
    rw [this]
    exact eq_zero_of_notMem_supp hr (by rw [hcon]; exact notMem_empty r)) k hk
  simp at this

/-- A column with a single entry `z` in the row `u`: the square of `u` is at most `z² + 1`, and at
most `z²` at an end. -/
theorem col_single {k u : ℕ} (hk : k ∈ C) (hu : u ∈ R) (h0 : ∀ r ∈ R, r ≠ u → v r k = 0) :
    ip v C u u ≤ v u k ^ 2 + 1 ∧ (IsEnd v R C u → ip v C u u ≤ v u k ^ 2) := by
  constructor <;> by_contra hcon <;> push Not at hcon
  · have := h.eq_zero_of_single (w := fun j => if j = k then 1 else 0) hu
      (fun r hr hne => by rw [dot_pi_single hk]; exact h0 r hr hne)
      (.inl (by rw [dot_pi_single hk]; omega)) k hk
    simp at this
  · have := h.eq_zero_of_single (w := fun j => if j = k then 1 else 0) hu
      (fun r hr hne => by rw [dot_pi_single hk]; exact h0 r hr hne)
      (.inr ⟨hcon.1, by rw [dot_pi_single hk]; omega⟩) k hk
    simp at this

/-- No column has two entries, in neighbours, with product `-1`. -/
theorem col_neighbours {k r s : ℕ} (hk : k ∈ C) (ha : Adj v R C r s)
    (h0 : ∀ q ∈ R, q ≠ r → q ≠ s → v q k = 0) : v r k * v s k ≠ -1 := by
  intro hcon
  rcases ha with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · have := h.eq_zero_of_neighbours (w := fun j => if j = k then 1 else 0) hl
      (fun q hq a b => by rw [dot_pi_single hk]; exact h0 q hq a b)
      (by rw [dot_pi_single hk, dot_pi_single hk]; exact hcon) k hk
    simp at this
  · have := h.eq_zero_of_neighbours (w := fun j => if j = k then 1 else 0) hl
      (fun q hq a b => by rw [dot_pi_single hk]; exact h0 q hq b a)
      (by rw [dot_pi_single hk, dot_pi_single hk, mul_comm]; exact hcon) k hk
    simp at this

/-- A column with two unit entries in ends of two paths: one of the rows has square two. -/
theorem col_pair {k u u' : ℕ} (hk : k ∈ C) (hu : IsEnd v R C u) (hu' : IsEnd v R C u')
    (hne : u ≠ u') (hsep : ¬ SamePath v R C u u')
    (h0 : ∀ r ∈ R, r ≠ u → r ≠ u' → v r k = 0) (h1 : v u k * v u k = 1)
    (h1' : v u' k * v u' k = 1) : ip v C u u = 2 ∨ ip v C u' u' = 2 := by
  by_contra hcon
  push Not at hcon
  have ha := h.two_le u hu.1
  have ha' := h.two_le u' hu'.1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.eq_zero_of_pair (w := fun j => if j = k then 1 else 0) hu hu' hlt hsep
      (fun r hr a b => by rw [dot_pi_single hk]; exact h0 r hr a b)
      (by rw [dot_pi_single hk]; exact sq_eq_one_of_mul h1)
      (by rw [dot_pi_single hk]; exact sq_eq_one_of_mul h1') (by omega) (by omega) k hk
    simp at this
  · have := h.eq_zero_of_pair (w := fun j => if j = k then 1 else 0) hu' hu hlt
      (fun hc => hsep hc.symm)
      (fun r hr a b => by rw [dot_pi_single hk]; exact h0 r hr b a)
      (by rw [dot_pi_single hk]; exact sq_eq_one_of_mul h1')
      (by rw [dot_pi_single hk]; exact sq_eq_one_of_mul h1) (by omega) (by omega) k hk
    simp at this

/-- A column with three alternating entries in a row and its neighbours: one neighbour has square
two. -/
theorem col_triple {k p : ℕ} (hk : k ∈ C) (hl : Link v R C p) (hl' : Link v R C (p + 1))
    (h0 : ∀ r ∈ R, r ≠ p → r ≠ p + 1 → r ≠ p + 2 → v r k = 0)
    (hd : v p k * v (p + 1) k = -1) (hd' : v (p + 1) k * v (p + 2) k = -1) :
    ip v C p p = 2 ∨ ip v C (p + 2) (p + 2) = 2 := by
  by_contra hcon
  push Not at hcon
  have ha := h.two_le p hl.1
  have ha' : 2 ≤ ip v C (p + 2) (p + 2) := h.two_le _ hl'.2.1
  have := h.eq_zero_of_triple (w := fun j => if j = k then 1 else 0) hl hl'
    (fun r hr a b c => by rw [dot_pi_single hk]; exact h0 r hr a b c)
    (by rw [dot_pi_single hk, dot_pi_single hk]; exact hd)
    (by rw [dot_pi_single hk, dot_pi_single hk]; exact hd') (by omega) (by omega) k hk
  simp at this

end IsConfig

/-- A product may be taken over any set of columns outside which one of the rows vanishes. -/
theorem ip_eq_of_subset {C' : Finset ℕ} (hC : C' ⊆ C) {r s : ℕ}
    (h0 : ∀ k ∈ C, k ∉ C' → v r k = 0) : ip v C' r s = ip v C r s :=
  sum_subset hC fun k hk hk' => by rw [h0 k hk hk', zero_mul]

section restrict

variable {R' C' : Finset ℕ}

/-- Some rows and as many columns form a configuration again if each product of two of the rows
is kept or cancelled and the squares stay at least two. -/
theorem IsConfig.restrict (h : IsConfig v R C) (hR : R' ⊆ R) (hcard : R'.card = C'.card)
    (htwo : ∀ r ∈ R', 2 ≤ ip v C' r r)
    (hprod : ∀ r ∈ R', ∀ s ∈ R', r ≠ s → ip v C' r s = 0 ∨ ip v C' r s = ip v C r s) :
    IsConfig v R' C' where
  card_eq := hcard
  two_le := htwo
  ip_eq_zero r hr s hs hrs h1 h2 := by
    rcases hprod r hr s hs hrs with e | e
    · exact e
    · rw [e]; exact h.ip_eq_zero r (hR hr) s (hR hs) hrs h1 h2
  ip_succ r hr hr1 := by
    rcases hprod r hr (r + 1) hr1 (by omega) with e | e
    · exact .inl e
    · rw [e]; exact h.ip_succ r (hR hr) (hR hr1)

variable (hR : R' ⊆ R)
  (hprod : ∀ r ∈ R', ∀ s ∈ R', r ≠ s → ip v C' r s = 0 ∨ ip v C' r s = ip v C r s)
include hR hprod

/-- Links among the remaining rows were links before. -/
theorem Link.of_restrict {r : ℕ} (hl : Link v R' C' r) : Link v R C r := by
  refine ⟨hR hl.1, hR hl.2.1, ?_⟩
  rcases hprod r hl.1 (r + 1) hl.2.1 (by omega) with e | e
  · exact absurd (e.symm.trans hl.2.2) (by norm_num)
  · exact e.symm.trans hl.2.2

/-- Neighbours among the remaining rows were neighbours before. -/
theorem Adj.of_restrict {r s : ℕ} (ha : Adj v R' C' r s) : Adj v R C r s :=
  ha.imp (fun x => ⟨x.1, x.2.of_restrict hR hprod⟩) fun x => ⟨x.1, x.2.of_restrict hR hprod⟩

/-- Rows on one path after a restriction were on one path before. -/
theorem SamePath.of_restrict {a b : ℕ} (hp : SamePath v R' C' a b) : SamePath v R C a b :=
  fun g h1 h2 => (hp g h1 h2).of_restrict hR hprod

/-- Ends stay ends. -/
theorem IsEnd.restrict {r : ℕ} (he : IsEnd v R C r) (hr : r ∈ R') : IsEnd v R' C' r :=
  isEnd_of_adj_unique hr fun _ _ ha hb =>
    he.adj_unique (ha.of_restrict hR hprod) (hb.of_restrict hR hprod)

end restrict

/-- Neighbours with unchanged product stay neighbours. -/
theorem Adj.restrict {R' C' : Finset ℕ} {r s : ℕ} (ha : Adj v R C r s) (hr : r ∈ R') (hs : s ∈ R')
    (he : ip v C' r s = ip v C r s) : Adj v R' C' r s := by
  rcases ha with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · exact .inl ⟨rfl, hr, hs, he.trans hl.2.2⟩
  · exact .inr ⟨rfl, hs, hr, by rw [ip_comm, he, ip_comm]; exact hl.2.2⟩

end Knot.SliceRibbon.Lisca
