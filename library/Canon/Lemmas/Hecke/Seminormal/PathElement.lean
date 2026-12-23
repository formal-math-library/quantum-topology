import Canon.Lemmas.Hecke.Seminormal.MatUnitTower

/-!
# Path elements of the Hecke algebra

For a standard tableau `S` with `m` cells and a number `n` of rows, the element
`HeckeAlgebraB.ContentRep.stdElt t n m S` of the Hecke algebra on `m` strands is defined by
recursion on `m`: it is `1` for `m = 0`, and the element of the truncation of `S`, included in
the algebra on `m + 1` strands, times the Lagrange polynomial in the last Jucys–Murphy element
that takes the value `1` at the quantum integer of the content of the last cell of `S` and `0`
at the quantum integers of the contents of the other cells in the first `n` rows that can be
added to the shape of the truncation.

The definition makes sense over every commutative ring and for every unit `t`, with
`Ring.inverse` for the denominators. The tableau `S` is *regular* at `t` when every step adds a
cell in the first `n` rows and all the denominators that occur along `S` are units
(`HeckeAlgebraB.ContentRep.IsRegular`). For an admissible `t` the element acts on words in `n`
letters as the diagonal matrix unit of `S`; at a root of unity the elements of the regular
tableaux replace the matrix units.

* `HeckeAlgebraB.ContentRep.addContents n μ`: the contents of the cells in the first `n` rows
  that can be added to `μ`.
* `HeckeAlgebraB.ContentRep.lagPoly`, `lagElt`: the Lagrange polynomial and its value at the last
  Jucys–Murphy element.
* `HeckeAlgebraB.ContentRep.stdElt`: the element of a standard tableau.
* `HeckeAlgebraB.ContentRep.IsRegular`: regular tableaux.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Polynomial

variable {R : Type*} [CommRing R]

/-- The contents of the cells in the first `n` rows that can be added to the Young diagram
`μ`: the cell at the end of row `i < n` can be added when `i = 0` or row `i - 1` is longer than
row `i`, and its content is the length of row `i` minus `i`. -/
def addContents (n : ℕ) (μ : YoungDiagram) : Finset ℤ :=
  ((Finset.range n).filter fun i => i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1)).image
    fun i => (μ.rowLen i : ℤ) - i

theorem mem_addContents {n : ℕ} {μ : YoungDiagram} {c : ℤ} :
    c ∈ addContents n μ ↔
      ∃ i, i < n ∧ (i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1)) ∧ (μ.rowLen i : ℤ) - i = c := by
  simp [addContents, and_assoc]

/-- The Lagrange polynomial of the content `c` among the contents of the cells in the first `n`
rows that can be added to `μ`: the product over the other contents `c'` of
`(X - [c']) / ([c] - [c'])`, with quantum integers at `t`. -/
noncomputable def lagPoly (t : Rˣ) (n : ℕ) (μ : YoungDiagram) (c : ℤ) : R[X] :=
  ∏ c' ∈ (addContents n μ).erase c,
    C (Ring.inverse (qnum t c - qnum t c')) * (X - C (qnum t c'))

/-- The value of the Lagrange polynomial of the content `c` at the last Jucys–Murphy element of
the Hecke algebra on `m + 1` strands. -/
noncomputable def lagElt (t : Rˣ) (n : ℕ) (μ : YoungDiagram) (c : ℤ) (m : ℕ) :
    HeckeAlgebraB R ((t : R) - 1) t (m + 1) :=
  aeval (jm t (m + 1) m) (lagPoly t n μ c)

/-- The element of the Hecke algebra of a standard tableau, for `n` rows: `1` for the empty
tableau, and the element of the truncation times the Lagrange polynomial of the content of the
last cell at the last Jucys–Murphy element. -/
noncomputable def stdElt (t : Rˣ) (n : ℕ) :
    ∀ m : ℕ, Std m → HeckeAlgebraB R ((t : R) - 1) t m
  | 0, _ => 1
  | m + 1, S => incl ((t : R) - 1) (t : R) (Nat.le_succ m) (stdElt t n m S.trunc) *
      lagElt t n S.trunc.shape (S.content (Fin.last m)) m

@[simp]
theorem stdElt_zero (t : Rˣ) (n : ℕ) (S : Std 0) : stdElt t n 0 S = 1 :=
  rfl

theorem stdElt_succ (t : Rˣ) (n : ℕ) {m : ℕ} (S : Std (m + 1)) :
    stdElt t n (m + 1) S = incl ((t : R) - 1) (t : R) (Nat.le_succ m) (stdElt t n m S.trunc) *
      lagElt t n S.trunc.shape (S.content (Fin.last m)) m :=
  rfl

/-- A standard tableau is regular at the unit `t`, for `n` rows, when every step adds a cell in
the first `n` rows and the quantum integer of its content differs by a unit from the quantum
integers of the contents of the other cells in the first `n` rows that can be added at that
step. -/
def IsRegular (t : Rˣ) (n : ℕ) : ∀ {m : ℕ}, Std m → Prop
  | 0, _ => True
  | m + 1, S => IsRegular t n S.trunc ∧ S.content (Fin.last m) ∈ addContents n S.trunc.shape ∧
      ∀ c' ∈ (addContents n S.trunc.shape).erase (S.content (Fin.last m)),
        IsUnit (qnum t (S.content (Fin.last m)) - qnum t c')

@[simp]
theorem isRegular_zero (t : Rˣ) (n : ℕ) (S : Std 0) : IsRegular t n S :=
  trivial

theorem isRegular_succ_iff (t : Rˣ) (n : ℕ) {m : ℕ} (S : Std (m + 1)) :
    IsRegular t n S ↔ IsRegular t n S.trunc ∧
      S.content (Fin.last m) ∈ addContents n S.trunc.shape ∧
      ∀ c' ∈ (addContents n S.trunc.shape).erase (S.content (Fin.last m)),
        IsUnit (qnum t (S.content (Fin.last m)) - qnum t c') :=
  Iff.rfl

end ContentRep

end HeckeAlgebraB
