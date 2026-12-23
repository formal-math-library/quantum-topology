/-
Minors of the matrix of a link with one more component.
-/
import Canon.Lemmas.Lescop.FormulaSum
import Canon.Lemmas.Lescop.SquareFreeSum
import Mathlib.Logic.Equiv.Option

/-!
# Minors of a bordered matrix and coefficients of square-free monomials

A matrix bordered by `ε = ±1` and `l` has the determinant `ε` times that of `e - ε l lᵀ`, and a
vanishing product of two sums in variables of square zero gives the vanishing of the coefficient
of the product of all the variables.

## Main definitions

* `Lescop.principalMinor`: a principal minor.
* `Lescop.SquareZeroRing`: polynomials modulo the squares of the variables.

## Main results

* `Lescop.det_compl_map_some`, `Lescop.det_compl_insertNone`
* `Lescop.formulaSum_option`
* `Lescop.sum_compl_mul_add_eq_zero`
-/

noncomputable section

namespace Lescop

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal minor on a set of indices. -/
def principalMinor (E : Matrix ι ι ℤ) (S : Finset ι) : ℤ :=
  (E.submatrix (Subtype.val : S → ι) Subtype.val).det

theorem principalMinor_univ (E : Matrix ι ι ℤ) : principalMinor E univ = E.det :=
  Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (p := (· ∈ univ)) mem_univ) E

theorem det_compl (E : Matrix ι ι ℤ) (J : Finset ι) :
    (E.submatrix (Subtype.val : {i // i ∉ J} → ι) Subtype.val).det = principalMinor E Jᶜ := by
  rw [principalMinor, ← Matrix.det_submatrix_equiv_self
    (Equiv.subtypeEquivRight (p := fun i => i ∉ J) (q := fun i => i ∈ Jᶜ) fun i => by simp)]
  rfl

/-- The determinant of a matrix bordered by `ε = ±1` and `l`. -/
theorem det_consMatrix {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (e : Matrix ι ι ℤ) (l : ι → ℤ) :
    (consMatrix e l ε).det = ε * (blowDownMatrix e l ε).det := by
  set D : Matrix PUnit.{1} PUnit.{1} ℤ := Matrix.of fun _ _ => ε with hD
  have hDD : D * D = 1 := by
    ext i j
    rcases hε with rfl | rfl <;> simp [hD, Matrix.mul_apply]
  let : Invertible D := ⟨D, hDD, hDD⟩
  have hinv : ⅟D = D := rfl
  rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm,
    show (consMatrix e l ε).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm
        (Equiv.optionEquivSumPUnit.{0} ι).symm =
      Matrix.fromBlocks e (Matrix.of fun i _ => l i) (Matrix.of fun _ j => l j) D by
      ext (i | i) (j | j) <;> rfl,
    Matrix.det_fromBlocks₂₂, Matrix.det_unique D, hinv]
  congr 1
  congr 1
  ext i j
  simp only [blowDownMatrix, hD, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_unique]
  ring

/-- A minor of a bordered matrix that keeps the new index is a bordered minor. -/
theorem det_compl_map_some_eq (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ) (J : Finset ι) :
    ((consMatrix e l ε).submatrix
      (Subtype.val : {o // o ∉ J.map Function.Embedding.some} → Option ι) Subtype.val).det =
      (consMatrix (e.submatrix (Subtype.val : {i // i ∉ J} → ι) Subtype.val)
        (fun i => l i.val) ε).det := by
  let g : Option {i // i ∉ J} ≃ {o // o ∉ J.map Function.Embedding.some} :=
    { toFun := fun o => ⟨o.map Subtype.val, by rcases o with _ | ⟨i, hi⟩ <;> simp [*]⟩
      invFun := fun o => match o with
        | ⟨none, _⟩ => none
        | ⟨some i, h⟩ => some ⟨i, by simpa using h⟩
      left_inv := by rintro (_ | ⟨i, hi⟩) <;> rfl
      right_inv := by rintro ⟨_ | i, h⟩ <;> rfl }
  rw [← Matrix.det_submatrix_equiv_self g, Matrix.submatrix_submatrix]
  congr 1
  ext (_ | i) (_ | j) <;> rfl

theorem det_compl_map_some {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (e : Matrix ι ι ℤ) (l : ι → ℤ)
    (J : Finset ι) :
    ((consMatrix e l ε).submatrix
      (Subtype.val : {o // o ∉ J.map Function.Embedding.some} → Option ι) Subtype.val).det =
      ε * principalMinor (blowDownMatrix e l ε) Jᶜ := by
  rw [det_compl_map_some_eq, det_consMatrix hε, ← det_compl]
  rfl

theorem det_compl_insertNone (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ) (J : Finset ι) :
    ((consMatrix e l ε).submatrix
      (Subtype.val : {o // o ∉ J.insertNone} → Option ι) Subtype.val).det =
      principalMinor e Jᶜ := by
  let g : {i // i ∉ J} ≃ {o // o ∉ J.insertNone} :=
    { toFun := fun i => ⟨some i.val, by simpa using i.prop⟩
      invFun := fun o => match o with
        | ⟨none, h⟩ => absurd (by simp) h
        | ⟨some i, h⟩ => ⟨i, by simpa using h⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_ | i, h⟩
        · exact absurd (by simp) h
        · rfl }
  rw [← det_compl, ← Matrix.det_submatrix_equiv_self g, Matrix.submatrix_submatrix]
  rfl

omit [Fintype ι] in
/-- A sum over the sets of `Option ι` by the membership of `none`. -/
theorem sum_finset_option [Fintype ι] {M : Type*} [AddCommMonoid M] (f : Finset (Option ι) → M) :
    ∑ J, f J = ∑ J : Finset ι, f (J.map Function.Embedding.some) +
      ∑ J : Finset ι, f J.insertNone := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun J : Finset (Option ι) => none ∉ J)]
  congr 1 <;> symm
  · refine Finset.sum_nbij' (fun J => J.map Function.Embedding.some) Finset.eraseNone
      (by simp) (by simp) (fun J _ => Finset.eraseNone_map_some J) (fun J hJ => ?_)
      fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    ext (_ | i) <;> simp [hJ]
  · refine Finset.sum_nbij' (fun J => J.insertNone) Finset.eraseNone
      (by simp) (by simp) (fun J _ => Finset.eraseNone_insertNone J) (fun J hJ => ?_)
      fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hJ
    ext (_ | i) <;> simp [hJ]

omit [Fintype ι] [DecidableEq ι] in
theorem figureEightOn_empty (E : Matrix ι ι ℤ) : figureEightOn E ∅ = 0 := by
  have : IsEmpty (Fin (∅ : Finset ι).card) := by rw [Finset.card_empty]; infer_instance
  rw [figureEightOn, figureEightLinking, Fintype.sum_eq_zero _ fun σ => Fintype.sum_empty _]
  simp

theorem formulaSum_eq_sum (E : Matrix ι ι ℤ) (ζ : Finset ι → ℚ) :
    formulaSum E ζ = ∑ J : Finset ι, if J.Nonempty then
      (principalMinor E Jᶜ : ℚ) * (ζ J + (-1) ^ J.card * (figureEightOn E J : ℚ) / 24) else 0 := by
  rw [formulaSum, Finset.sum_filter]
  simp only [det_compl]

/-- The sum for a bordered matrix, by the membership of the new index. -/
theorem formulaSum_option {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (e : Matrix ι ι ℤ) (l : ι → ℤ)
    (ζ : Finset (Option ι) → ℚ) :
    formulaSum (consMatrix e l ε) ζ =
      (∑ J : Finset ι, if J.Nonempty then
        (ε : ℚ) * principalMinor (blowDownMatrix e l ε) Jᶜ * (ζ (J.map Function.Embedding.some) +
          (-1) ^ J.card *
            (figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : ℚ) / 24) else 0) +
      ∑ J : Finset ι, (principalMinor e Jᶜ : ℚ) * (ζ J.insertNone +
        (-1) ^ (J.card + 1) * (figureEightOn (consMatrix e l ε) J.insertNone : ℚ) / 24) := by
  rw [formulaSum, Finset.sum_filter, sum_finset_option]
  simp only [Finset.map_nonempty, det_compl_map_some hε, det_compl_insertNone, Finset.card_map,
    Finset.card_insertNone, Int.cast_mul, Finset.insertNone_nonempty, if_true]

/-! ### The coefficient of the product of all the variables -/

variable (ι) in
/-- Polynomials with rational coefficients modulo the squares of the variables. -/
abbrev SquareZeroRing : Type _ :=
  MvPolynomial ι ℚ ⧸ Ideal.span (Set.range fun i : ι => (MvPolynomial.X i : MvPolynomial ι ℚ) ^ 2)

/-- The variable `i` of the square-zero ring. -/
def squareZeroVar (i : ι) : SquareZeroRing ι := Ideal.Quotient.mk _ (MvPolynomial.X i)

omit [Fintype ι] [DecidableEq ι] in
theorem squareZeroVar_mul_self (i : ι) : squareZeroVar i * squareZeroVar i = 0 := by
  rw [squareZeroVar, ← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

open MvPolynomial in
theorem prod_squareZeroVar_mul (S : Finset ι) (c : ℚ) :
    (∏ i ∈ S, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) c =
      Ideal.Quotient.mk _ (monomial (squareFree S) c) := by
  have h : (monomial (squareFree S) c : MvPolynomial ι ℚ) = (∏ i ∈ S, X i) * C c := by
    have hs : squareFree S = ∑ i ∈ S, Finsupp.single i 1 := by
      ext j
      simp [squareFree_apply, Finset.sum_apply', Finsupp.single_apply]
    rw [hs, ← mul_one c, ← C_mul_monomial, monomial_sum_one]
    simp only [X, mul_one]
    ring
  rw [h, map_mul, map_prod]
  rfl

theorem squareFree_add_eq_univ_iff (S J : Finset ι) :
    squareFree S + squareFree J = squareFree univ ↔ S = Jᶜ := by
  constructor
  · intro h
    ext i
    have := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, squareFree_apply, mem_univ, if_true] at this
    split_ifs at this with h1 h2 <;> simp_all
  · rintro rfl
    ext i
    simp only [Finsupp.add_apply, squareFree_apply, mem_univ, if_true, mem_compl]
    split_ifs <;> simp_all

open MvPolynomial in
/-- Vanishing of a sum of two products gives the vanishing of its coefficient of all the
variables. -/
theorem sum_compl_mul_add_eq_zero (f g f' g' : Finset ι → ℚ)
    (h : (∑ S, (∏ i ∈ S, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (f S)) *
        (∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (g J)) +
      (∑ S, (∏ i ∈ S, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (f' S)) *
        (∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (g' J)) = 0) :
    ∑ J, (f Jᶜ * g J + f' Jᶜ * g' J) = 0 := by
  simp only [prod_squareZeroVar_mul, ← map_sum, ← map_mul, ← map_add,
    Ideal.Quotient.eq_zero_iff_mem] at h
  have hcoeff : ∀ p ∈ Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι ℚ) ^ 2),
      coeff (squareFree univ) p = 0 := by
    intro p hp
    rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, pow_two, ← mul_assoc, coeff_mul_X', coeff_mul_X']
    split_ifs with h1 h2 <;>
      simp [Finsupp.mem_support_iff, squareFree_apply] at *
  have h0 := hcoeff _ h
  simp only [coeff_add, Finset.mul_sum, Finset.sum_mul, coeff_sum, monomial_mul,
    coeff_monomial, squareFree_add_eq_univ_iff] at h0
  simpa [Finset.sum_add_distrib] using h0

end Lescop
