import Canon.Lemmas.Cluster.CoefficientTransfer.Transfer
import Canon.Published3.Cluster.PrincipalWeight
import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# Homogeneous Laurent polynomials with principal coefficients

The proofs call a Laurent polynomial in the cluster variables and the coefficients homogeneous of
degree `δ` when each exponent `(b, a)` satisfies `b = δ + B a`.  This is Mathlib's homogeneous part
`AddMonoidAlgebra.gradeBy` for the official weight of Laurent monomials with principal coefficients.

## Main result

* `Published3.Links.PrincipalDegree.isHomogeneousFor_iff_mem_gradeBy`
-/

namespace Published3.Links.PrincipalDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Homogeneous Laurent polynomials.**  The polynomials that the proofs call homogeneous of degree
`δ` for the matrix `B` are those of degree `δ` in Mathlib's sense, when the monomial with the
exponents `b` at the cluster variables and `a` at the coefficients has its official weight, the
exchange matrix of that notion being the transpose of `B`. -/
theorem isHomogeneousFor_iff_mem_gradeBy {B : Matrix ι ι ℤ} {δ : ι → ℤ}
    {G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))} :
    _root_.Cluster.IsHomogeneousFor B δ G ↔ G ∈ AddMonoidAlgebra.gradeBy ℤ
      (fun e : (ι → ℤ) × (ι → ℤ) =>
        Cluster.principalMonomialWeight B.transpose (Sum.elim e.1 e.2)) δ := by
  have h (b a : ι → ℤ) :
      Cluster.principalMonomialWeight B.transpose (Sum.elim b a) = b - B.mulVec a := by
    ext i
    simp [Cluster.principalMonomialWeight, Fintype.linearCombination_apply,
      _root_.Cluster.principalWeight, Matrix.mulVec, dotProduct, Pi.single_apply, sub_eq_add_neg,
      mul_comm]
  exact forall₂_congr fun e _ => by rw [← sub_eq_iff_eq_add, ← h]

end Published3.Links.PrincipalDegree
