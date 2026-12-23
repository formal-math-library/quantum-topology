import Canon.Bridge.Proofs.Cluster.ThetaBases.Principal

/-!
# The exchange matrix with principal coefficients

The proofs on theta bases write the exchange matrix of the seed with principal coefficients with the
identity below the matrix `ε`. The official matrix of the fixed data with principal coefficients has
the coordinates of scattering diagrams, in which the row of an index `i` is multiplied by `D / d i`,
`D` being the least common multiple of the multipliers `d`. So the official matrix is the matrix of
the proofs in these coordinates, and for multipliers `1` the two are equal.

## Main results

* `Published3.Links.PrincipalMatrix.scaledMatrix_eq_iff`
* `Published3.Links.PrincipalMatrix.eq_principalCoefficientMatrix`
-/

namespace Published3.Links.PrincipalMatrix

open Cluster Matrix

variable {n : ℕ} (ex : Finset (Fin n)) (ε : Matrix (Fin n) (Fin n) ℤ)

/-- The columns of the transpose of `ε` at the exchangeable indices. -/
abbrev columns : Matrix (Fin n) ex ℤ :=
  Matrix.of fun i j => ε j i

/-- **The exchange matrix with principal coefficients.** For all multipliers `d`, the matrix of the
proofs is the only one that is the official matrix of the fixed data with principal coefficients in
the coordinates of scattering diagrams. -/
theorem scaledMatrix_eq_iff (d : Fin n → ℕ+) (M : Matrix (Fin n ⊕ Fin n)
      (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) ℤ) :
    scaledMatrix (Sum.elim d d) M =
        principalCoefficientMatrix (scaledMatrix d (columns ex ε)) d ↔
      M = principalExchangeMatrix ex ε := by
  rw [show principalCoefficientMatrix (scaledMatrix d (columns ex ε)) d =
    scaledMatrix (Sum.elim d d) (principalExchangeMatrix ex ε) from
      (scaledMatrix_principalExchangeMatrix ex d ε).symm]
  refine ⟨fun h => Matrix.ext fun i j => ?_, fun h => by rw [h]⟩
  exact mul_left_cancel₀ (multiplierLcm_div_ne_zero (Sum.elim d d) i) (congrFun (congrFun h i) j)

/-- For multipliers `1` the matrix of the proofs is the official one. -/
theorem eq_principalCoefficientMatrix :
    principalExchangeMatrix ex ε = principalCoefficientMatrix (columns ex ε) 1 := by
  have h : multiplierLcm (1 : Fin n → ℕ+) = 1 := by
    refine Nat.dvd_one.1 (Finset.lcm_dvd fun i _ => ?_)
    simp
  ext (i | i) j <;> simp [principalExchangeMatrix, principalCoefficientMatrix, h]

end Published3.Links.PrincipalMatrix
