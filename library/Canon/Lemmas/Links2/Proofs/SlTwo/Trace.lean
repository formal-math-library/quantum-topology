import Canon.Lemmas.LieSuper.SlTwoTrace.Power
import Canon.Lemmas.Links2.SlTwo.Irreducible
import Canon.Published2.SlTwo.ContragredientVerma

/-!
# The representations of `sl(2)` in the trace formulas

For the traces of powers in the representation of `sl(2)` of dimension `n + 1` the proofs write the
element with the rows `a, b` and `c, -a` as `a H + b E + c F`.  They take its matrix, the weights of
the basis vectors and its action on polynomials.  The matrix is that of the official irreducible
representation in the basis of monomials: binomial coefficients carry one to the other, and over any
ring it is the transpose of the official matrix of the transpose.  The weights are the diagonal
entries of the matrix of `H`, and the action on polynomials is the official one by differential
operators with highest weight `n`.

## Main results

* `Published2.Links.SlTwo.rep_eq_transpose`, `Published2.Links.SlTwo.rep_eq_irreducible`
* `Published2.Links.SlTwo.weight_eq_irreducible`
* `Published2.Links.SlTwo.action_eq_contragredientVerma`
-/

open LieAlgebra.SpecialLinear Polynomial

namespace Published2.Links.SlTwo

/-- The matrices of the proofs by their entries. -/
theorem rep_apply {R : Type*} [CommRing R] (n : ℕ) (A : sl (Fin 2) R) (i k : Fin (n + 1)) :
    SlTwoTrace.rep (n + 1) (A.1 0 0) (A.1 0 1) (A.1 1 0) i k =
      if i = k then (n - 2 * k) * A.1 0 0
      else if (i : ℕ) + 1 = k then k * A.1 0 1
      else if (k : ℕ) + 1 = i then (n - k) * A.1 1 0
      else 0 := by
  simp only [SlTwoTrace.rep, SlTwoTrace.weight, Matrix.of_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

/-- **The matrices agree**: over any ring the matrix of `a H + b E + c F` in the proofs is the
transpose of the official matrix of the transpose. -/
theorem rep_eq_transpose {R : Type*} [CommRing R] (n : ℕ) {A B : sl (Fin 2) R}
    (hB : B.1 = A.1.transpose) : SlTwoTrace.rep (n + 1) (A.1 0 0) (A.1 0 1) (A.1 1 0) =
      (SlTwo.irreducible n B).transpose := by
  ext i k
  rw [rep_apply, Matrix.transpose_apply, SlTwo.irreducible_apply, hB]
  by_cases hik : i = k
  · simp [hik]
  · simp only [hik, Ne.symm hik, if_false, Matrix.transpose_apply]
    split_ifs with h1 h2 h2
    · omega
    · rw [← h1]
      push_cast
      ring
    · rw [← h2]
      push_cast
      ring
    · rfl

/-- Over a field of characteristic zero the two matrices are conjugate by binomial coefficients, for
all elements of `sl(2)` at once. -/
theorem rep_eq_irreducible {K : Type*} [Field K] [CharZero K] (n : ℕ) (A : sl (Fin 2) K) :
    SlTwoTrace.rep (n + 1) (A.1 0 0) (A.1 0 1) (A.1 1 0) =
      SlTwo.binomials K n * SlTwo.irreducible n A * (SlTwo.binomials K n)⁻¹ :=
  SlTwo.eq_binomials_mul (rep_apply n A)

/-- **The weights agree**: they are the diagonal entries of the matrix of `H`, the element with the
rows `1, 0` and `0, -1`. -/
theorem weight_eq_irreducible {R : Type*} [CommRing R] {n : ℕ} {h : sl (Fin 2) R}
    (hh : h.1 = !![1, 0; 0, -1]) (i : Fin (n + 1)) :
    (SlTwoTrace.weight (n + 1) i : R) = SlTwo.irreducible n h i i := by
  simp [SlTwoTrace.weight, SlTwo.irreducible_apply, hh]

/-- **The actions on polynomials agree**: `a H + b E + c F` acts in the proofs as this element of
`sl(2)` acts in the official contragredient Verma module with highest weight `n - 1`. -/
theorem action_eq_contragredientVerma (n : ℕ) (A : sl (Fin 2) ℂ) (p : ℂ[X]) :
    SlTwoTrace.action n (A.1 0 0) (A.1 0 1) (A.1 1 0) p =
      SlTwo.contragredientVerma (n - 1 : ℂ) A p := by
  have h2 : (C 2 : ℂ[X]) = 2 := rfl
  simp [SlTwoTrace.action, SlTwo.contragredientVerma, h2]
  ring

end Published2.Links.SlTwo
