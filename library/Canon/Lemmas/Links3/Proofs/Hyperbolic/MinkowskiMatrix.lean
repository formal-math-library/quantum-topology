import Canon.Lemmas.Hyperbolic.Turnover.NormalPair
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# Vectors of Minkowski space as Hermitian matrices

The Hermitian matrix of a vector of Minkowski space, with which a proof of the library multiplies
reflections, is its image under the official isomorphism of Minkowski space with the space of
Hermitian matrices.

## Main results

* `Published3.Links.MinkowskiMatrix.herm_eq`: the two matrices are equal.
-/

namespace Published3.Links.MinkowskiMatrix

/-- **The Hermitian matrix of a vector** is the official one. -/
theorem herm_eq (x : Fin 4 → ℝ) :
    Hyperbolic.Turnover.herm x = (HyperboloidModel.hermitian x : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hyperbolic.Turnover.herm, HyperboloidModel.hermitian, mul_comm]

end Published3.Links.MinkowskiMatrix
