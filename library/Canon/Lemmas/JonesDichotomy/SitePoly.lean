import Canon.Lemmas.JonesDichotomy.Proj
import Canon.Lemmas.JonesDichotomy.SiteWord
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The matrix of polynomials of a site word

With `z` the square root of the variable of the Jones polynomial and the loop value
`δ = -z - z⁻¹`, the letters of a braid word are normalised to `1 + z e_i` (positive) and
`-z² - z e_i` (negative), so that a twist region of `2 k` positive letters is `q + (z⁴) ^ k p`
and one of `2 k` negative letters is `p + (z⁴) ^ k q`, for the idempotents `p = e_i / δ` and
`q = 1 - p`. A site of a site word is then a matrix of polynomials in the four variables, and the
site word the product of these matrices.

## Main definitions

* `JonesRep.Generic.normLetterNat`, `JonesRep.Generic.normWordNat`: the normal form of the
  matrix of a braid word with letters written as numbers.
* `JonesRep.Generic.sitePoly`, `JonesRep.Generic.siteWordPoly`: the matrix of polynomials of a
  site and of a site word.
-/

namespace JonesRep.Generic

open JonesDichotomy

variable {K : Type*} [Field K]

/-- The normal form of a letter written as a number, at the square root `z` of the variable:
`1 + z e_i` for a positive letter and `-z² - z e_i` for a negative one (`e_i` is zero when
there is no such generator). -/
def normLetterNat (z : K) (r n ℓ : ℕ) (x : ℕ × Bool) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  if x.2 then 1 + z • tlOrZero (-z - z⁻¹) r n ℓ x.1
  else -(z ^ 2 • 1) - z • tlOrZero (-z - z⁻¹) r n ℓ x.1

/-- The normal form of the matrix of a braid word with letters written as numbers: the product
of the normal forms of its letters, the first letter leftmost. -/
def normWordNat (z : K) (r n ℓ : ℕ) (W : List (ℕ × Bool)) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  (W.map (normLetterNat z r n ℓ)).prod

/-- A matrix of complex numbers as a matrix of constant polynomials in the four variables. -/
noncomputable def constPoly {r n ℓ : ℕ} (M : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) :
    Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ) :=
  M.map fun c => (MvPolynomial.C c : MvPolynomial (Fin 4) ℂ)

/-- The matrix of polynomials of a site. For a swap: the normal form of its word divided by
`z⁸`. For a twist region with the variable `X`: `q + X p` if it is positive and `p + X q` if it
is negative, with `p = e_i / δ` and `q = 1 - p`. For the full twist with the variable `X`: the
diagonal matrix with the entry `1` at the walks with the vertex `1` at the place `4`, the entry
`X` at those with the vertex `3` there, and `X³` at the others. -/
noncomputable def sitePoly (z : ℂ) (r n ℓ : ℕ) (s : Site) :
    Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ) :=
  (![constPoly (z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat s.2.1)),
    if s.2.2.1 then
      constPoly (1 - proj (-z - z⁻¹) r n ℓ s.2.1) +
        (MvPolynomial.X s.2.2.2 : MvPolynomial (Fin 4) ℂ) •
          constPoly (proj (-z - z⁻¹) r n ℓ s.2.1)
    else
      constPoly (proj (-z - z⁻¹) r n ℓ s.2.1) +
        (MvPolynomial.X s.2.2.2 : MvPolynomial (Fin 4) ℂ) •
          constPoly (1 - proj (-z - z⁻¹) r n ℓ s.2.1),
    Matrix.diagonal fun P : Path r n ℓ =>
      if P.vertex 4 = 1 then (1 : MvPolynomial (Fin 4) ℂ)
      else if P.vertex 4 = 3 then MvPolynomial.X s.2.2.2 else MvPolynomial.X s.2.2.2 ^ 3] :
    Fin 3 → Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ)) s.1

/-- The matrix of polynomials of a site word: the product of the matrices of its sites, the
first site leftmost. -/
noncomputable def siteWordPoly (z : ℂ) (r n ℓ : ℕ) (W : List Site) :
    Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ) :=
  (W.map (sitePoly z r n ℓ)).prod

end JonesRep.Generic
