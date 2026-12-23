/-
The two terms of the complex of two Koszul factorizations of rank one, with their coordinates.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulExterior
import Canon.Lemmas.MatrixFactorization.KoszulRowComplex
import Canon.Lemmas.MatrixFactorization.Splitting

/-!
# The splitting of the complex of two Koszul factorizations of rank one

For polynomials `α`, `β`, `γ` the complex `MatrixFactorization.koszulRowComplex` has the two
terms `{α β, γ}` and `{α, β γ}`, with grading shifts, in the order given by the sign of the
crossing.  This file splits it into these two terms, gives each of them its coordinates of rank
one, and computes the one nonzero matrix entry of the differential in these coordinates: it is
the diagonal map `(β, 1)` for a positive crossing and `(1, β)` otherwise.

## Main declarations

* `KhovanovRozansky.Rasmussen.koszulRowSplitting`: the splitting into the two terms.
* `KhovanovRozansky.Rasmussen.koszulRowSplitting_deg`,
  `KhovanovRozansky.Rasmussen.koszulRowSplitting_mat_eq_zero`: the cohomological degrees of the
  terms, and the vanishing of the matrix entries other than the one from the first term to the
  second.
* `KhovanovRozansky.Rasmussen.koszulRowCoord`: the coordinates of rank one of the two terms.
* `KhovanovRozansky.Rasmussen.koszulRowCoord_mat`: the matrix entry from the first term to the
  second, in coordinates.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

section RowSplitting

variable {ι : Type} (n : ℕ) {α β γ : MvPolynomial ι ℚ}

/-- The first entry of the term `b` of the complex of `{α β, γ}` and `{α, β γ}`: the complex of
a positive crossing starts with `{α β, γ}`, the other one with `{α, β γ}`. -/
noncomputable def rowFst (α β : MvPolynomial ι ℚ) (positive b : Bool) : MvPolynomial ι ℚ :=
  if positive = b then α else α * β

/-- The second entry of the term `b` of the complex of `{α β, γ}` and `{α, β γ}`. -/
noncomputable def rowSnd (β γ : MvPolynomial ι ℚ) (positive b : Bool) : MvPolynomial ι ℚ :=
  if positive = b then β * γ else γ

/-- The degree of the odd basis element of the term `b`, before the grading shift. -/
def rowOdd (n : ℕ) (positive b : Bool) : ℤ :=
  if positive = b then n + 1 - (2 * n - 2) else n + 1 - 2 * n

/-- The grading shift of the term `b`. -/
def rowShift (n : ℕ) (positive b : Bool) : ℤ :=
  if positive then (if b then -1 + -(n : ℤ) else 1 - n) else (if b then n - 1 else -1 + n)

/-- The cohomological degree of the term `b`. -/
def rowCohDeg (positive b : Bool) : ℤ :=
  if positive then (if b then 1 else 0) else (if b then 0 else -1)

variable (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2) (hγ : HasDegree γ 2)

/-- The splitting of the complex of two Koszul factorizations of rank one into its two
terms. -/
noncomputable def koszulRowSplitting (positive : Bool) :
    Splitting (koszulRowComplex n hα hβ hγ positive) Bool :=
  match positive with
  | true => Splitting.double (koszulRowChiZero n hα hβ hγ)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  | false => Splitting.double (koszulRowChiOne n hα hβ hγ)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

/-- The cohomological degrees of the two terms. -/
theorem koszulRowSplitting_deg (positive b : Bool) :
    (koszulRowSplitting n hα hβ hγ positive).deg b = rowCohDeg positive b := by
  cases positive <;> cases b <;> rfl

/-- Only the matrix entry from the first term to the second can be nonzero. -/
theorem koszulRowSplitting_mat_eq_zero (positive : Bool) {b b' : Bool}
    (h : ¬(b = false ∧ b' = true)) : (koszulRowSplitting n hα hβ hγ positive).mat b b' = 0 := by
  cases positive
  · exact Splitting.double_mat_of_ne (koszulRowChiOne n hα hβ hγ) _ h
  · exact Splitting.double_mat_of_ne (koszulRowChiZero n hα hβ hγ) _ h

/-- The coordinates of rank one of the two terms: each term is a Koszul factorization of rank
one with its potential rewritten and its grading shifted. -/
noncomputable def koszulRowCoord (positive b : Bool) :
    RankOneCoord ((koszulRowSplitting n hα hβ hγ positive).obj b) (rowFst α β positive b)
      (rowSnd β γ positive b) (rowOdd n positive b) (rowShift n positive b) :=
  match positive, b with
  | true, false =>
    RankOneCoord.koszul (n := n) (k := 2 * n) ((hα.mul hβ).congr (by ring))
      (hγ.congr (by ring)) (mul_assoc α β γ) (1 - n)
  | true, true =>
    RankOneCoord.koszul (n := n) (k := 2 * n - 2) hα ((hβ.mul hγ).congr (by ring)) rfl
      (-1 + -(n : ℤ))
  | false, false =>
    RankOneCoord.koszul (n := n) (k := 2 * n - 2) hα ((hβ.mul hγ).congr (by ring)) rfl
      (-1 + (n : ℤ))
  | false, true =>
    RankOneCoord.koszul (n := n) (k := 2 * n) ((hα.mul hβ).congr (by ring))
      (hγ.congr (by ring)) (mul_assoc α β γ) (n - 1)

/-- In these coordinates the matrix entry from the first term to the second is diagonal:
`(β, 1)` for the complex of a positive crossing and `(1, β)` for the other one. -/
theorem koszulRowCoord_mat (positive : Bool)
    (x : ((koszulRowSplitting n hα hβ hγ positive).obj false).carrier) :
    (koszulRowCoord n hα hβ hγ positive true).toLin
        (((koszulRowSplitting n hα hβ hγ positive).mat false true).1 x) =
      Matrix.toLin' !![if positive then β else 1, 0; 0, if positive then 1 else β]
        ((koszulRowCoord n hα hβ hγ positive false).toLin x) := by
  cases positive
  · have hm : (koszulRowSplitting n hα hβ hγ false).mat false true =
        koszulRowChiOne n hα hβ hγ := Splitting.double_mat_false_true _ _
    have h1 : ((koszulRowSplitting n hα hβ hγ false).mat false true).1 x =
        Matrix.toLin' !![1, 0; 0, β] (show Fin 2 → MvPolynomial ι ℚ from x) :=
      congrArg (fun f : (koszulRowOne n hα hβ hγ).gradingShift (-1 + n) ⟶
        (koszulRowZero n hα hβ hγ).gradingShift (n - 1) => f.1 x) hm
    refine (RankOneCoord.koszul_toLin (n := n) (k := 2 * n) ((hα.mul hβ).congr (by ring))
      (hγ.congr (by ring)) (mul_assoc α β γ) (n - 1) _).trans ?_
    refine h1.trans ?_
    exact congrArg (Matrix.toLin' !![1, 0; 0, β]) (RankOneCoord.koszul_toLin (n := n)
      (k := 2 * n - 2) hα ((hβ.mul hγ).congr (by ring)) rfl (-1 + (n : ℤ)) x).symm
  · have hm : (koszulRowSplitting n hα hβ hγ true).mat false true =
        koszulRowChiZero n hα hβ hγ := Splitting.double_mat_false_true _ _
    have h1 : ((koszulRowSplitting n hα hβ hγ true).mat false true).1 x =
        Matrix.toLin' !![β, 0; 0, 1] (show Fin 2 → MvPolynomial ι ℚ from x) :=
      congrArg (fun f : (koszulRowZero n hα hβ hγ).gradingShift (1 - n) ⟶
        (koszulRowOne n hα hβ hγ).gradingShift (-1 + -n) => f.1 x) hm
    refine (RankOneCoord.koszul_toLin (n := n) (k := 2 * n - 2) hα
      ((hβ.mul hγ).congr (by ring)) rfl (-1 + -(n : ℤ)) _).trans ?_
    refine h1.trans ?_
    exact congrArg (Matrix.toLin' !![β, 0; 0, 1]) (RankOneCoord.koszul_toLin (n := n)
      (k := 2 * n) ((hα.mul hβ).congr (by ring)) (hγ.congr (by ring)) (mul_assoc α β γ)
      (1 - n) x).symm

end RowSplitting

end Rasmussen

end KhovanovRozansky
