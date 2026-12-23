/-
Hodge integrals of polynomials in the Chern classes as integrals over the moduli spaces.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.TaylorPart
import Canon.Lemmas.GromovWitten.Mumford.Insertion

/-!
# Polynomials in the Chern classes of the Hodge bundle

Where the integrals with Chern characters of the Hodge bundle are the numbers `hodgeCharNumber`,
the integral of a polynomial in the Chern classes is the number `hodgeNumber` of the polynomial.

## Main definitions

* `GromovWitten.chernClassOf y j`: the Chern class `λ_j` of a bundle with the Chern characters `y`.

## Main results

* `GromovWitten.integral_aeval_chernClassOf_eq`: the integrals of polynomials.
-/

open StableMappingClass.Moduli
open Finset MvPolynomial

noncomputable section

namespace GromovWitten

/-- **The Chern class** `λ_j` of a bundle whose Chern character of degree `2i + 1` is `y i` and
whose other characters of positive degree are zero. -/
def chernClassOf {A : Type*} [CommRing A] [Algebra ℂ A] (y : ℕ → A) (j : ℕ) : A :=
  aeval y (MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j))

variable {M : ModuliIntersectionData.{1}} {y : ℕ → ∀ g n, evenRing (M.space g n)} {g n : ℕ}

/-- The integral of a polynomial in the classes `y j` from those of the monomials. -/
theorem integral_aeval_eq_evalMonomials (k : Fin n → ℕ) (Q : MvPolynomial ℕ ℂ) :
    M.integral g n ((∏ i, evenPsi M i ^ k i) * aeval (fun i => y i g n) Q :
        evenRing (M.space g n)) = evalMonomials (fun c => insertedIntegral M y g c k) Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial s x =>
    rw [evalMonomials_monomial, aeval_monomial, insertedIntegral, insertedClass,
      mul_left_comm, Algebra.algebraMap_eq_smul_one, smul_one_mul, ← smul_eq_mul (a := x),
      ← map_smul]
    congr 3
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
    rfl
  | add P Q hP hQ => rw [map_add, mul_add, map_add, ← hP, ← hQ, ← map_add]; rfl

/-- **The integral of a polynomial in the Chern classes.** -/
theorem integral_aeval_chernClassOf_eq (k : Fin n → ℕ)
    (h : ∀ c, insertedIntegral M y g c k = (hodgeCharNumber g c (univ.val.map k) : ℂ))
    (P : MvPolynomial ℕ ℂ) :
    M.integral g n ((∏ i, evenPsi M i ^ k i) * aeval (chernClassOf fun i => y i g n) P :
        evenRing (M.space g n)) = hodgeNumber g (univ.val.map k) P := by
  have e : aeval (chernClassOf fun i => y i g n) P = aeval (fun i => y i g n)
      (eval₂ C (fun j => MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => rw [map_add, hP, hQ, eval₂_add, map_add]
    | mul_X P j hP => rw [map_mul, hP, eval₂_mul, map_mul, aeval_X, eval₂_X, chernClassOf]
  rw [hodgeNumber_eq_evalMonomials, e, integral_aeval_eq_evalMonomials]
  simp only [h, eq_ratCast]

end GromovWitten
