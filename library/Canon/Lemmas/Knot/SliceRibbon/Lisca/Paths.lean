/-
Chains of neighbouring rows and columns with two unit entries.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Columns
import Mathlib.Data.List.Chain

/-!
# Chains of neighbours

A list of rows in which successive rows are neighbours runs through consecutive numbers.  A list
is closed when it contains the neighbours of its rows; a chain that is closed is a whole path.  A
column with unit entries in exactly two rows, one of square two, determines the second column of
that row.

## Main results

* `Knot.SliceRibbon.Lisca.lt_iff_lt_of_isChain`: a chain does not jump over a number.
* `Knot.SliceRibbon.Lisca.IsPairCol.exists_other`: the second column at a row of square two.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {l : List ℕ}

/-- A row has at most two neighbours. -/
theorem Adj.eq_or_eq {r a b c : ℕ} (ha : Adj v R C r a) (hb : Adj v R C r b) (hc : Adj v R C r c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  rcases ha with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rcases hb with ⟨eb, -⟩ | ⟨eb, -⟩ <;>
    rcases hc with ⟨ec, -⟩ | ⟨ec, -⟩ <;> omega

/-- A chain of neighbours does not jump over a number outside it. -/
theorem lt_iff_lt_of_isChain {s : ℕ} (hl : l.IsChain (Adj v R C)) (hs : s ∉ l) :
    ∀ x ∈ l, ∀ y ∈ l, (x < s ↔ y < s) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.isChain_cons] at hl
    rw [List.mem_cons, not_or] at hs
    suffices ha : ∀ y ∈ l, (a < s ↔ y < s) by
      intro x hx y hy
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact ha y hy
      · exact (ha x hx).symm
      · exact ih hl.2 hs.2 x hx y hy
    intro y hy
    cases l with
    | nil => simp at hy
    | cons b l =>
      have hb : (a < s ↔ b < s) := by
        have hbs : b ≠ s := fun e => hs.2 (e ▸ List.mem_cons_self)
        rcases hl.1 b rfl with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      exact hb.trans (ih hl.2 hs.2 b List.mem_cons_self y hy)

/-- In a chain without repetition the only neighbour of the first row is the second. -/
theorem Adj.eq_head {x y : ℕ} (hl : (x :: l).IsChain (Adj v R C)) (hx : x ∉ l) (hy : y ∈ l)
    (ha : Adj v R C x y) : l.head? = some y := by
  cases l with
  | nil => simp at hy
  | cons b l =>
    rw [List.isChain_cons] at hl
    have h2 := lt_iff_lt_of_isChain hl.2 hx b List.mem_cons_self y hy
    rcases hl.1 b rfl with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases ha with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp only [List.head?_cons, Option.some.injEq] <;> omega

/-- The list `l` contains the neighbours of its rows. -/
def Closed (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (l : List ℕ) : Prop :=
  ∀ x ∈ l, ∀ y, Adj v R C x y → y ∈ l

/-- A closed list that meets a chain contains it. -/
theorem Closed.mem_of_isChain {m : List ℕ} (hc : Closed v R C m) (hl : l.IsChain (Adj v R C))
    {x : ℕ} (hx : x ∈ l) (hxm : x ∈ m) : ∀ y ∈ l, y ∈ m := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.isChain_cons] at hl
    cases l with
    | nil =>
      intro y hy
      rw [List.mem_singleton] at hx hy
      exact hy ▸ hx ▸ hxm
    | cons b l =>
      have hab := hl.1 b rfl
      suffices h : a ∈ m by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · exact ih hl.2 List.mem_cons_self (hc a h b hab) y hy
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hxm
      · exact hc b (ih hl.2 hx hxm b List.mem_cons_self) a hab.symm

/-- A closed list contains every row on a path with one of its rows. -/
theorem Closed.mem_of_samePath (hc : Closed v R C l) {x y : ℕ} (hp : SamePath v R C x y)
    (hx : x ∈ l) : y ∈ l := by
  have up : ∀ d x y, y = x + d → SamePath v R C x y → (x ∈ l ↔ y ∈ l) := by
    intro d
    induction d with
    | zero => rintro x y rfl -; rfl
    | succ d ih =>
      rintro x y rfl hp
      have hd := ih x (x + d) rfl fun g h1 h2 => hp g (by omega) (by omega)
      have hl : Link v R C (x + d) := hp _ (by omega) (by omega)
      exact hd.trans ⟨fun h => hc _ h _ (.inl ⟨rfl, hl⟩), fun h => hc _ h _ (.inr ⟨rfl, hl⟩)⟩
  rcases le_total x y with h | h
  · exact (up (y - x) x y (by omega) hp).1 hx
  · exact (up (x - y) y x (by omega) hp.symm).2 hx

/-- The weights of the rows of a list. -/
def wts (v : ℕ → ℕ → ℤ) (C : Finset ℕ) (l : List ℕ) : List ℤ :=
  l.map fun r => ip v C r r

/-- The weights of a list with a further first row. -/
@[simp] theorem wts_cons (x : ℕ) (l : List ℕ) :
    wts v C (x :: l) = ip v C x x :: wts v C l := rfl

/-- The weights of the empty list. -/
@[simp] theorem wts_nil : wts v C [] = [] := rfl

/-- The weights of a reversed list. -/
@[simp] theorem wts_reverse (l : List ℕ) : wts v C l.reverse = (wts v C l).reverse :=
  List.map_reverse

/-- The weights of a concatenation. -/
@[simp] theorem wts_append (l m : List ℕ) : wts v C (l ++ m) = wts v C l ++ wts v C m :=
  List.map_append

/-- The column `k` has unit entries in the two rows `a` and `b` and no other entry. -/
structure IsPairCol (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (k a b : ℕ) : Prop where
  /-- It is a column. -/
  mem : k ∈ C
  /-- The first is a row. -/
  left_mem : a ∈ R
  /-- The second is a row. -/
  right_mem : b ∈ R
  /-- The two rows differ. -/
  ne : a ≠ b
  /-- The first entry is a unit. -/
  left_sq : v a k * v a k = 1
  /-- The second entry is a unit. -/
  right_sq : v b k * v b k = 1
  /-- There is no further entry. -/
  eq_zero : ∀ r ∈ R, r ≠ a → r ≠ b → v r k = 0

/-- The two rows can be exchanged. -/
theorem IsPairCol.symm {k a b : ℕ} (hp : IsPairCol v R C k a b) : IsPairCol v R C k b a :=
  ⟨hp.mem, hp.right_mem, hp.left_mem, hp.ne.symm, hp.right_sq, hp.left_sq,
    fun r hr h1 h2 => hp.eq_zero r hr h2 h1⟩

/-- If a row `u` of square two shares a column with a single other row `w`, not a neighbour, then
its second column `j` meets `w`, and beside `u` and `w` exactly the neighbours of `u`. -/
theorem IsPairCol.exists_other (h : IsConfig v R C) {g u w : ℕ} (hp : IsPairCol v R C g u w)
    (h2 : ip v C u u = 2) (hn : ¬ Adj v R C u w) :
    ∃ j ∈ C, j ≠ g ∧ v u j * v u j = 1 ∧ v w j * v w j = 1 ∧
      v u g * v w g + v u j * v w j = 0 ∧ (∀ l ∈ C, l ≠ g → l ≠ j → v u l = 0) ∧
      (∀ r, Adj v R C u r → r ≠ w ∧ v u j * v r j = -1) ∧
      ∀ r ∈ R, r ≠ u → r ≠ w → ¬ Adj v R C u r → v r j = 0 := by
  obtain ⟨hug, j, hj, hjg, huj, h0⟩ :=
    exists_other_of_ip_two hp.mem h2 (by have := hp.left_sq; intro e; simp [e] at this)
  have hip : ∀ r, ip v C u r = v u g * v r g + v u j * v r j := fun r => by
    rw [ip, sum_eq_add g j hjg.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
      (fun hh => absurd hp.mem hh) (fun hh => absurd hj hh)]
  have huw := (hip w).symm.trans (h.ip_eq_zero_of_not_adj hp.left_mem hp.right_mem hp.ne hn)
  have hwj : v w j * v w j = 1 := by
    have e : v u j * v w j = -(v u g * v w g) := by linarith
    calc v w j * v w j = (v u j * v u j) * (v w j * v w j) := by rw [huj, one_mul]
      _ = (v u j * v w j) * (v u j * v w j) := by ring
      _ = (v u g * v u g) * (v w g * v w g) := by rw [e]; ring
      _ = 1 := by rw [hug, hp.right_sq, one_mul]
  refine ⟨j, hj, hjg, huj, hwj, huw, h0, fun r hr => ?_, fun r hr hru hrw hna => ?_⟩
  · obtain ⟨-, hrR, hru, hm, -⟩ := hr.spec
    have hrw : r ≠ w := fun e => hn (e ▸ hr)
    refine ⟨hrw, ?_⟩
    rw [hip, hp.eq_zero r hrR hru.symm hrw, mul_zero, zero_add] at hm
    exact hm
  · have hz := h.ip_eq_zero_of_not_adj hp.left_mem hr (Ne.symm hru) hna
    rw [hip, hp.eq_zero r hr hru hrw, mul_zero, zero_add] at hz
    exact (mul_eq_zero.1 hz).resolve_left fun e => by simp [e] at huj

end Knot.SliceRibbon.Lisca
