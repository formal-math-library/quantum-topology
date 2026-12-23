import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.FrobeniusKernel
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.FrobeniusKernel
import Canon.Published3.AlgebraicGroup.FrobeniusKernelMaps
import Canon.Published3.Hopf.DualMap

/-!
# The Frobenius map of the general linear group and the inclusions of its Frobenius kernels

The proofs describe these maps by the coordinate algebras in the entries of `g - 1` for the generic
matrix `g`, and by the transposes between the dual Hopf algebras.

## Main results

* `Published3.Links.FrobeniusKernel.frobeniusAlg_coordinateEquiv`: the comorphism of the Frobenius
  map.
* `Published3.Links.FrobeniusKernel.inclusion_eq_dualMap`: the inclusion of a smaller kernel, on the
  dual Hopf algebras.
-/

namespace Published3.Links.FrobeniusKernel

open GarsideBaxter.FiniteGeneration.GeneralLinear

variable {k : Type*} [Field k] {n : Type} [DecidableEq n] {p r s : ℕ} [CharP k p] [Fact p.Prime]
  [Fintype n]

/-- **The Frobenius maps** have the same comorphism. -/
theorem frobeniusAlg_coordinateEquiv (x : GLFrobeniusKernel k n p r) :
    Coordinate.frobeniusAlg k n p r (coordinateEquiv k n p r x) =
      coordinateEquiv k n p (r + 1) (GLFrobeniusKernel.frobenius k n p r x) :=
  DFunLike.congr_fun (f := (Coordinate.frobeniusAlg k n p r).comp (toCoordinate k n p r))
    (g := (toCoordinate k n p (r + 1)).comp (GLFrobeniusKernel.frobenius k n p r))
    (GLFrobeniusKernel.algHom_ext fun i j => by
      simp [toCoordinate_entry, Coordinate.frobeniusAlg_entry]) x

/-- **The inclusion of a smaller kernel** is the official transpose of the restriction of
functions. -/
theorem inclusion_eq_dualMap (h : s ≤ r) :
    Distribution.inclusion k n p h = dualMap (Coordinate.restrict k n p h) :=
  rfl

end Published3.Links.FrobeniusKernel
