/-
Polynomials with the monomials in some variables replaced by numbers.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.PhaseFactor
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.StarProduct
import Canon.FurtherTheorems.BVBFVGluing.PositionState

/-!
# Weights of monomials

The integral over the times replaces the monomials in the values `∫ v` at these times by numbers.

## Main definitions

* `FurtherTheorems.BVBFVGluing.weightMap`: such a map.

## Main results

* `FurtherTheorems.BVBFVGluing.pderiv_aeval`: the chain rule for polynomials.
* `FurtherTheorems.BVBFVGluing.weightMap_eq_of_zero`: Euler's relation.
-/

open MeasureTheory MvPolynomial

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

section Chain

variable {R : Type*} [CommRing R] {S T : Type*} [Fintype S]

/-- **The chain rule** for polynomials. -/
theorem pderiv_aeval (g : S → MvPolynomial T R) (t : T) (f : MvPolynomial S R) :
    pderiv t (aeval g f) = ∑ u, aeval g (pderiv u f) * pderiv t (g u) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add f f' hf hf' => simp only [map_add, hf, hf', add_mul, Finset.sum_add_distrib]
  | mul_X f s hf =>
    simp only [map_mul, aeval_X, pderiv_mul, hf, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => by ring
    · rw [Finset.sum_eq_single s (fun u _ hu => by simp [Pi.single_apply, Ne.symm hu]) (by simp)]
      simp

end Chain

section Weights

variable {k : ℕ} {σ : Type} (w w' : (Fin k →₀ ℕ) → ℂ)

/-- The linear map that replaces the monomials in the first variables by numbers. -/
def weightMap : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
    MvPolynomial σ (LaurentPolynomial ℂ) :=
  (basisMonomials (Fin k ⊕ σ) (LaurentPolynomial ℂ)).constr (LaurentPolynomial ℂ) fun a =>
    monomial (Finsupp.sumFinsuppEquivProdFinsupp a).2
      (hbarMonomial (w (Finsupp.sumFinsuppEquivProdFinsupp a).1) 0)

theorem weightMap_monomial (a : Fin k ⊕ σ →₀ ℕ) (c : LaurentPolynomial ℂ) :
    weightMap w (monomial a c) = monomial (Finsupp.sumFinsuppEquivProdFinsupp a).2
      (c * hbarMonomial (w (Finsupp.sumFinsuppEquivProdFinsupp a).1) 0) := by
  have h := (basisMonomials (Fin k ⊕ σ) (LaurentPolynomial ℂ)).constr_basis (LaurentPolynomial ℂ)
    (fun a => monomial (R := LaurentPolynomial ℂ) (Finsupp.sumFinsuppEquivProdFinsupp a).2
      (hbarMonomial (w (Finsupp.sumFinsuppEquivProdFinsupp a).1) 0)) a
  rw [coe_basisMonomials] at h
  rw [show monomial a c = c • monomial a (1 : LaurentPolynomial ℂ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, weightMap, h, smul_monomial, smul_eq_mul]

/-- It commutes with products by the other variables. -/
theorem weightMap_X_mul (x : σ) (f : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ)) :
    weightMap w (X (Sum.inr x) * f) = X x * weightMap w f := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [X, monomial_mul, one_mul, weightMap_monomial, weightMap_monomial, X, monomial_mul, one_mul]
    have h1 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr x) 1 + a)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp a).1 := by
      ext l
      simp [Finsupp.single_apply]
    have h2 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr x) 1 + a)).2 =
        Finsupp.single x 1 + (Finsupp.sumFinsuppEquivProdFinsupp a).2 := by
      classical
      ext l
      simp [Finsupp.single_apply]
    rw [h1, h2]
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]

/-- It commutes with the derivatives by the other variables. -/
theorem weightMap_pderiv (x : σ) (f : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ)) :
    weightMap w (pderiv (Sum.inr x) f) = pderiv x (weightMap w f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [pderiv_monomial, weightMap_monomial, weightMap_monomial, pderiv_monomial]
    have h1 : (Finsupp.sumFinsuppEquivProdFinsupp (a - Finsupp.single (Sum.inr x) 1)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp a).1 := by
      ext l
      simp [Finsupp.single_apply]
    have h2 : (Finsupp.sumFinsuppEquivProdFinsupp (a - Finsupp.single (Sum.inr x) 1)).2 =
        (Finsupp.sumFinsuppEquivProdFinsupp a).2 - Finsupp.single x 1 := by
      classical
      ext l
      simp [Finsupp.single_apply]
    rw [h1, h2]
    exact congrArg (monomial _) (mul_right_comm c _ _)
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **Euler's relation**: a weight that is zero on constants sees a polynomial through its
derivatives. -/
theorem weightMap_eq_of_zero (h0 : w 0 = 0) (f : MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ)) :
    weightMap w f = weightMap (fun a => w a / (a.degree : ℂ))
      (∑ l, X (Sum.inl l) * pderiv (Sum.inl l) f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    simp only [X_mul_pderiv_monomial]
    rw [← Finset.sum_smul, map_nsmul, weightMap_monomial, weightMap_monomial, ← map_nsmul]
    congr 1
    set b := (Finsupp.sumFinsuppEquivProdFinsupp a).1
    have hb : ∑ l, a (Sum.inl l) = b.degree := (Finsupp.degree_eq_sum b).symm
    rw [hb, nsmul_eq_mul, ← mul_assoc, mul_comm (b.degree : LaurentPolynomial ℂ), mul_assoc]
    congr 1
    rw [show (b.degree : LaurentPolynomial ℂ) = hbarMonomial (b.degree : ℂ) 0 by
      simp [hbarMonomial], hbarMonomial_mul, add_zero]
    congr 1
    by_cases hd : b.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff b).1 hd, h0]
      simp
    · rw [mul_div_cancel₀]
      exact Nat.cast_ne_zero.2 hd
  | add f g hf hg =>
    rw [map_add, hf, hg, ← map_add, ← Finset.sum_add_distrib]
    simp only [map_add, mul_add]

end Weights

end FurtherTheorems.BVBFVGluing
