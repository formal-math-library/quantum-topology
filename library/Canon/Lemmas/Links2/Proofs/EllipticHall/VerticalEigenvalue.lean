import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Published2.VerticalEigenvalue

/-!
# The eigenvalues of the vertical generators of the elliptic Hall algebra

The proofs write the eigenvalue of `u_(0,k)` on the Macdonald function of a partition as
`EllipticHall.HallAlgebra.verticalEigenvalue`. It is the official `Published2.verticalEigenvalue`.

## Main result

* `Published2.Links.EllipticHall.verticalEigenvalue_eq`: the two numbers agree.
-/

namespace Published2.Links.EllipticHall

/-- The **eigenvalue of `u_(0,k)`** of the proofs is the official one, for all parameters, all
partitions and all `k`. -/
theorem verticalEigenvalue_eq {K : Type*} [Field K] (q t : K) (μ : YoungDiagram) (k : ℤ) :
    _root_.EllipticHall.HallAlgebra.verticalEigenvalue q t μ k =
      Published2.verticalEigenvalue q t μ k :=
  rfl

end Published2.Links.EllipticHall
