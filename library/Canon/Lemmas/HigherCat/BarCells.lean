import Canon.Lemmas.HigherCat.Bar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# The bar construction as labellings of cells

A multi-simplex of shape `m` of the k-fold bar construction of an additive commutative monoid
`A` is a box function on the grid of shape `m`. Such a function is the same thing as a
labelling of the cells of the grid by elements of `A`: its value on a box is the sum of the
labels of the cells in the box.

## Main definitions and results

* `HigherCat.GridCell m`: the cells of the grid of shape `m`.
* `HigherCat.boxSum a`: the box function of a labelling `a` of the cells.
* `HigherCat.IsBoxFunction.ext_of_cells`: a box function is determined by its values on the
  cells.
* `HigherCat.barSet.cellsEquiv`: the multi-simplices of shape `m` are the labellings of the
  cells.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ} {A : Type u} [AddCommMonoid A] {m : Fin k → SimplexCategory}

/-- The cells of the grid of shape `m`: in each direction `i` one of the `(m i).len` elementary
intervals, given by its lower end. -/
abbrev GridCell (m : Fin k → SimplexCategory) : Type :=
  ∀ i : Fin k, Fin (m i).len

/-- The lowest corner of a cell. -/
def GridCell.low (c : GridCell m) : GridVertex m := fun i => (c i).castSucc

/-- The highest corner of a cell. -/
def GridCell.high (c : GridCell m) : GridVertex m := fun i => (c i).succ

/-- The sum of the labels of the cells that lie in the box between two grid vertices. -/
def boxSum (a : GridCell m → A) (p q : GridVertex m) : A :=
  ∑ c with ∀ i, p i ≤ (c i).castSucc ∧ (c i).succ ≤ q i, a c

/-- The sum of the labels of the cells in a box is a box function: a box without a cell has sum
zero, and cutting a box in two divides its cells among the two parts. -/
theorem isBoxFunction_boxSum (a : GridCell m → A) : IsBoxFunction A (boxSum a) := by
  refine ⟨fun p q ⟨i, hi⟩ => ?_, fun i p q y hp hq => ?_⟩
  · refine Finset.sum_eq_zero fun c hc => ?_
    have h := (Finset.mem_filter.1 hc).2 i
    exact absurd ((h.1.trans_lt (Fin.castSucc_lt_succ (i := c i))).trans_le h.2)
      (not_lt.2 hi)
  · unfold boxSum
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun c : GridCell m => (c i).succ ≤ y),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · refine Finset.sum_congr (Finset.filter_congr fun c _ => ⟨fun h j => ?_, fun h => ?_⟩)
        fun _ _ => rfl
      · by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨(h.1 j).1, h.2⟩
        · rw [Function.update_of_ne hj]
          exact h.1 j
      · refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj
            have := h j
            rw [Function.update_self] at this
            exact ⟨this.1, this.2.trans hq⟩
          · have := h j
            rwa [Function.update_of_ne hj] at this
        · have := h i
          rw [Function.update_self] at this
          exact this.2
    · refine Finset.sum_congr (Finset.filter_congr fun c _ => ⟨fun h j => ?_, fun h => ?_⟩)
        fun _ _ => rfl
      · by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨Fin.le_castSucc_iff.2 (not_le.1 h.2), (h.1 j).2⟩
        · rw [Function.update_of_ne hj]
          exact h.1 j
      · refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj
            have := h j
            rw [Function.update_self] at this
            exact ⟨hp.trans this.1, this.2⟩
          · have := h j
            rwa [Function.update_of_ne hj] at this
        · have := h i
          rw [Function.update_self] at this
          exact not_le.2 (Fin.le_castSucc_iff.1 this.1)

/-- The box between the two corners of a cell contains that cell only: the sum is its label. -/
theorem boxSum_low_high (a : GridCell m → A) (c : GridCell m) :
    boxSum a c.low c.high = a c := by
  have h : (Finset.univ.filter fun c' : GridCell m =>
      ∀ i, c.low i ≤ (c' i).castSucc ∧ (c' i).succ ≤ c.high i) = {c} := by
    ext c'
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      funext i
      exact le_antisymm (Fin.succ_le_succ_iff.1 (h i).2) (Fin.castSucc_le_castSucc_iff.1 (h i).1)
    · rintro rfl
      exact ⟨Finset.mem_univ _, fun i => ⟨le_rfl, le_rfl⟩⟩
  unfold boxSum
  rw [h, Finset.sum_singleton]

/-- A box function is determined by its values on the cells: a box with more than one cell can
be cut in two smaller boxes. -/
theorem IsBoxFunction.ext_of_cells {f g : GridVertex m → GridVertex m → A}
    (hf : IsBoxFunction A f) (hg : IsBoxFunction A g)
    (h : ∀ c : GridCell m, f c.low c.high = g c.low c.high) : f = g := by
  have key : ∀ (N : ℕ) (p q : GridVertex m), ∑ i, ((q i : ℕ) - (p i : ℕ)) = N →
      f p q = g p q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro p q hN
      by_cases h0 : ∃ i, q i ≤ p i
      · rw [hf.1 p q h0, hg.1 p q h0]
      · have h0' : ∀ i, (p i : ℕ) < q i := fun i => not_le.1 fun hi => h0 ⟨i, hi⟩
        by_cases h1 : ∃ i, (p i : ℕ) + 1 < q i
        · obtain ⟨i, hi⟩ := h1
          have hq := (q i).2
          let y : Fin ((m i).len + 1) := ⟨p i + 1, by omega⟩
          have hpy : p i ≤ y := Fin.le_def.2 (Nat.le_succ _)
          have hyq : y ≤ q i := Fin.le_def.2 hi.le
          have s1 : ∑ j, ((Function.update q i y j : ℕ) - (p j : ℕ)) < N := by
            rw [← hN]
            refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
            · by_cases hj : j = i
              · subst hj
                rw [Function.update_self]
                show (p j : ℕ) + 1 - p j ≤ q j - p j
                omega
              · rw [Function.update_of_ne hj]
            · rw [Function.update_self]
              show (p i : ℕ) + 1 - p i < q i - p i
              omega
          have s2 : ∑ j, ((q j : ℕ) - (Function.update p i y j : ℕ)) < N := by
            rw [← hN]
            refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
            · by_cases hj : j = i
              · subst hj
                rw [Function.update_self]
                show (q j : ℕ) - (p j + 1) ≤ q j - p j
                omega
              · rw [Function.update_of_ne hj]
            · rw [Function.update_self]
              show (q i : ℕ) - (p i + 1) < q i - p i
              omega
          rw [hf.2 i p q y hpy hyq, hg.2 i p q y hpy hyq, ih _ s1 _ _ rfl, ih _ s2 _ _ rfl]
        · have h1' : ∀ i, (q i : ℕ) = p i + 1 := fun i => by
            have := h0' i
            have := not_lt.1 fun hi => h1 ⟨i, hi⟩
            omega
          let c : GridCell m := fun i => ⟨p i, by
            have := (q i).2
            have := h1' i
            omega⟩
          have hp : p = c.low := rfl
          have hq : q = c.high := funext fun i => Fin.ext (h1' i)
          rw [hp, hq]
          exact h c
  funext p q
  exact key _ p q rfl

/-- The value of a box function on a box is the sum of its values on the cells in the box. -/
theorem IsBoxFunction.eq_boxSum {f : GridVertex m → GridVertex m → A}
    (hf : IsBoxFunction A f) : f = boxSum fun c => f c.low c.high :=
  hf.ext_of_cells (isBoxFunction_boxSum _) fun c =>
    (boxSum_low_high (fun c => f c.low c.high) c).symm

variable (A) in
/-- The multi-simplices of shape `m` of the k-fold bar construction of `A` are the labellings
of the cells of the grid of shape `m` by elements of `A`: the label of a cell is the value on
its two corners, and a labelling gives the function whose value on a box is the sum of the
labels of the cells in the box. -/
def barSet.cellsEquiv (m : Fin k → SimplexCategory) :
    (barSet k A).obj (op m) ≃ (GridCell m → A) where
  toFun x c := x.1 c.low c.high
  invFun a := ⟨boxSum a, isBoxFunction_boxSum a⟩
  left_inv x := Subtype.ext x.2.eq_boxSum.symm
  right_inv a := funext (boxSum_low_high a)

/-- The value of a multi-simplex of the bar construction on a box is the sum of the labels of
the cells in the box. -/
theorem barSet.apply_eq_sum (x : (barSet k A).obj (op m)) (p q : GridVertex m) :
    x.1 p q = ∑ c with ∀ i, p i ≤ (c i).castSucc ∧ (c i).succ ≤ q i,
      barSet.cellsEquiv A m x c :=
  congrFun (congrFun x.2.eq_boxSum p) q

end HigherCat
