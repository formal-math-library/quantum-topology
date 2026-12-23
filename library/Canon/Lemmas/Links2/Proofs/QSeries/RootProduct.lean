import Canon.Other.Proofs.Lemmas.DiagramAlgebra.GaussianRepresentation.Coefficient
import Canon.Published2.QPower

/-!
# Products of linear factors with powers as roots

The product of the `X + v ^ i` over `i < L`, whose coefficients are Gaussian binomial coefficients
up to powers of `v`, is the official q-analogue of the power `(X + 1) ^ L`.
-/

namespace Published2.Links.QSeries

open Polynomial

/-- For every element `v` of a field and every number of factors, the product of the proofs is the
official q-analogue of the power `(X + 1) ^ L` at `q = v`. -/
theorem rootProd_eq_qPower {K : Type*} [Field K] (v : K) (L : ℕ) :
    Canon.rootProd v L = Published2.qPower X 1 (C v) L := by
  simp only [Canon.rootProd, Published2.qPower, one_mul, C_pow]

end Published2.Links.QSeries
