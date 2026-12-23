/-
Homotopies from the inverses of the entries of a partial bijection.
-/
import Mathlib.Data.Matrix.Mul

/-!
# Matrices with at most one entry in each row and column

Such a matrix `A` has a partial inverse, the transpose of the inverses of its entries.  If `A`
squares to zero and a diagonal `ε` agrees at the two ends of every entry and vanishes where there
is no entry, then `ε` times the partial inverse is a homotopy from zero to `ε`, and it
anticommutes with every matrix that anticommutes with `A` and keeps the ends of entries and `ε`.

* `FloerLinks.Sweep.IsMonomial`: at most one entry in each row and column.
* `FloerLinks.Sweep.IsMonomial.mul_homotopy`: the homotopy.
* `FloerLinks.Sweep.IsMonomial.homotopy_anticomm`: it anticommutes.
-/

namespace FloerLinks.Sweep

open Matrix

variable {n K : Type*} [Field K] {A B : Matrix n n K} {ε : n → K}

/-- At most one entry in each row and in each column is not zero. -/
structure IsMonomial (A : Matrix n n K) : Prop where
  /-- At most one entry in a row. -/
  row : ∀ {x y y'}, A x y ≠ 0 → A x y' ≠ 0 → y = y'
  /-- At most one entry in a column. -/
  col : ∀ {x x' y}, A x y ≠ 0 → A x' y ≠ 0 → x = x'

/-- The transpose of the inverses of the entries. -/
def entrywiseInverse (A : Matrix n n K) : Matrix n n K := fun x y => (A y x)⁻¹

open Classical in
/-- One at the rows with an entry. -/
noncomputable def hasRow (A : Matrix n n K) (x : n) : K := if ∃ y, A x y ≠ 0 then 1 else 0

open Classical in
/-- One at the columns with an entry. -/
noncomputable def hasCol (A : Matrix n n K) (y : n) : K := if ∃ x, A x y ≠ 0 then 1 else 0

variable [Fintype n] [DecidableEq n]

/-- A matrix times its partial inverse projects on the rows with an entry. -/
theorem IsMonomial.mul_entrywiseInverse (hA : IsMonomial A) :
    A * entrywiseInverse A = diagonal (hasRow A) := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : ∃ y, A x y ≠ 0
  · obtain ⟨y, hy⟩ := h
    rw [Finset.sum_eq_single y (fun y' _ hne => by
      rw [show A x y' = 0 from by_contra fun h' => hne (hA.row h' hy), zero_mul]) (by simp)]
    by_cases hxz : x = z
    · subst hxz
      rw [if_pos rfl, hasRow, if_pos ⟨y, hy⟩, entrywiseInverse, mul_inv_cancel₀ hy]
    · rw [if_neg hxz, entrywiseInverse,
        show A z y = 0 from by_contra fun h' => hxz (hA.col hy h'), inv_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun y _ => by rw [not_ne_iff.1 (not_exists.1 h y), zero_mul]]
    split_ifs <;> simp [hasRow, h]

/-- The partial inverse times the matrix projects on the columns with an entry. -/
theorem IsMonomial.entrywiseInverse_mul (hA : IsMonomial A) :
    entrywiseInverse A * A = diagonal (hasCol A) := by
  classical
  ext y z
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : ∃ x, A x y ≠ 0
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x (fun x' _ hne => by
      rw [entrywiseInverse, show A x' y = 0 from by_contra fun h' => hne (hA.col h' hx), inv_zero,
        zero_mul]) (by simp)]
    by_cases hyz : y = z
    · subst hyz
      rw [if_pos rfl, hasCol, if_pos ⟨x, hx⟩, entrywiseInverse, inv_mul_cancel₀ hx]
    · rw [if_neg hyz, show A x z = 0 from by_contra fun h' => hyz (hA.row hx h'), mul_zero]
  · rw [Finset.sum_eq_zero fun x _ => by
      rw [entrywiseInverse, not_ne_iff.1 (not_exists.1 h x), inv_zero, zero_mul]]
    split_ifs <;> simp [hasCol, h]

/-- A diagonal that agrees at the ends of the entries commutes with the matrix. -/
theorem mul_diagonal_of_agree (hε : ∀ x y, A x y ≠ 0 → ε x = ε y) :
    A * diagonal ε = diagonal ε * A := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : A x y = 0
  · rw [h, zero_mul, mul_zero]
  · rw [hε x y h, mul_comm]

/-- **The homotopy.**  If the matrix squares to zero, a diagonal that agrees at the ends of its
entries and vanishes elsewhere is a boundary. -/
theorem IsMonomial.mul_homotopy (hA : IsMonomial A) (hsq : A * A = 0)
    (hε : ∀ x y, A x y ≠ 0 → ε x = ε y)
    (hsupp : ∀ x, ε x ≠ 0 → (∃ y, A x y ≠ 0) ∨ ∃ y, A y x ≠ 0) :
    A * (diagonal ε * entrywiseInverse A) + diagonal ε * entrywiseInverse A * A = diagonal ε := by
  classical
  rw [← Matrix.mul_assoc, mul_diagonal_of_agree hε, Matrix.mul_assoc, Matrix.mul_assoc,
    hA.mul_entrywiseInverse, hA.entrywiseInverse_mul, ← Matrix.mul_add, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h0 : ε x = 0
  · rw [h0, zero_mul]
  · have hboth : ¬((∃ y, A x y ≠ 0) ∧ ∃ y, A y x ≠ 0) := by
      rintro ⟨⟨y, hy⟩, z, hz⟩
      refine mul_ne_zero hz hy ?_
      have e := congrFun (congrFun hsq z) y
      rw [Matrix.mul_apply, Finset.sum_eq_single x (fun w _ hne => by
        rw [show A z w = 0 from by_contra fun h' => hne (hA.row h' hz), zero_mul]) (by simp)] at e
      exact e
    rcases hsupp x h0 with h | h
    · simp [hasRow, hasCol, h, show ¬∃ y, A y x ≠ 0 from fun h' => hboth ⟨h, h'⟩]
    · simp [hasRow, hasCol, h, show ¬∃ y, A x y ≠ 0 from fun h' => hboth ⟨h', h⟩]

/-- **The homotopy anticommutes** with a matrix that anticommutes with `A` and joins only indices
alike. -/
theorem IsMonomial.homotopy_anticomm (hA : IsMonomial A) (hAB : A * B + B * A = 0)
    (hrow : ∀ x z, B x z ≠ 0 → hasRow A x = hasRow A z)
    (hcol : ∀ x z, B x z ≠ 0 → hasCol A x = hasCol A z)
    (hε : ∀ x z, B x z ≠ 0 → ε x = ε z) :
    B * (diagonal ε * entrywiseInverse A) + diagonal ε * entrywiseInverse A * B = 0 := by
  classical
  set g := entrywiseInverse A
  have hright : g * diagonal (hasRow A) = g := by
    ext x y
    rw [Matrix.mul_diagonal]
    by_cases h : A y x = 0
    · simp [g, entrywiseInverse, h]
    · rw [hasRow, if_pos ⟨x, h⟩, mul_one]
  have hleft : diagonal (hasCol A) * g = g := by
    ext x y
    rw [Matrix.diagonal_mul]
    by_cases h : A y x = 0
    · simp [g, entrywiseInverse, h]
    · rw [hasCol, if_pos ⟨y, h⟩, one_mul]
  have key : g * B = -(B * g) :=
    calc g * B = g * (diagonal (hasRow A) * B) := by rw [← Matrix.mul_assoc, hright]
      _ = g * (B * (A * g)) := by
        rw [← mul_diagonal_of_agree hrow, hA.mul_entrywiseInverse]
      _ = g * ((B * A) * g) := by rw [Matrix.mul_assoc]
      _ = g * ((-(A * B)) * g) := by rw [eq_neg_of_add_eq_zero_right hAB]
      _ = -(g * A * B * g) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(B * (diagonal (hasCol A) * g)) := by
        rw [hA.entrywiseInverse_mul, ← mul_diagonal_of_agree hcol, Matrix.mul_assoc]
      _ = -(B * g) := by rw [hleft]
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, mul_diagonal_of_agree hε, Matrix.mul_neg,
    ← Matrix.mul_assoc, add_neg_cancel]

end FloerLinks.Sweep
