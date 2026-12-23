import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.FrobeniusKernel
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.FrobeniusKernel
import Canon.Published3.AlgebraicGroup.FrobeniusKernelMaps
import Canon.Published3.Hopf.DualMap

/-!
# The maps between the Frobenius kernels of the general linear group

The isomorphism between the two coordinate algebras of a Frobenius kernel takes the restriction to a
smaller kernel and the comorphism of the Frobenius map to each other.  The map of the group algebras
is the transpose of this comorphism.

## Main results

* `Published3.Links.FrobeniusKernel.frobenius_coordinateEquiv`: the Frobenius map.
* `Published3.Links.FrobeniusKernel.restrictAlg_coordinateEquiv`, `restrict_coordinateEquiv`: the
  restriction.
* `Published3.Links.FrobeniusKernel.distribution_frobenius_eq`: the map of the group algebras.
-/

namespace Published3.Links.FrobeniusKernel

open GarsideBaxter.FiniteGeneration.GeneralLinear

variable {k : Type*} [Field k] {n : Type} [DecidableEq n] [Fintype n] {p r s : ℕ} [CharP k p]
  [Fact p.Prime]

/-- The comorphisms of the Frobenius map agree. -/
theorem frobenius_coordinateEquiv (x : GLFrobeniusKernel k n p r) :
    Coordinate.frobenius k n p r (coordinateEquiv k n p r x) =
      coordinateEquiv k n p (r + 1) (GLFrobeniusKernel.frobenius k n p r x) :=
  DFunLike.congr_fun
    (f := (Coordinate.frobenius k n p r).comp (coordinateEquiv k n p r).toBialgHom)
    (g := (coordinateEquiv k n p (r + 1)).toBialgHom.comp (GLFrobeniusKernel.frobenius k n p r))
    (GLFrobeniusKernel.bialgHom_ext fun i j => by
      simp [coordinateEquiv_entry, Coordinate.frobenius_entry]) x

/-- The restrictions to a smaller kernel agree as maps of algebras. -/
theorem restrictAlg_coordinateEquiv (h : s ≤ r) (x : GLFrobeniusKernel k n p r) :
    Coordinate.restrictAlg k n p h (coordinateEquiv k n p r x) =
      coordinateEquiv k n p s (GLFrobeniusKernel.restrict k n p h x) :=
  DFunLike.congr_fun
    (f := (Coordinate.restrict k n p h).comp (coordinateEquiv k n p r).toBialgHom)
    (g := (coordinateEquiv k n p s).toBialgHom.comp (GLFrobeniusKernel.restrict k n p h))
    (GLFrobeniusKernel.bialgHom_ext fun i j => by
      simp [coordinateEquiv_entry, Coordinate.restrict_entry]) x

/-- The restrictions to a smaller kernel agree. -/
theorem restrict_coordinateEquiv (h : s ≤ r) (x : GLFrobeniusKernel k n p r) :
    Coordinate.restrict k n p h (coordinateEquiv k n p r x) =
      coordinateEquiv k n p s (GLFrobeniusKernel.restrict k n p h x) :=
  restrictAlg_coordinateEquiv h x

/-- The map of the group algebras is the transpose of the comorphism of the Frobenius map. -/
theorem distribution_frobenius_eq :
    Distribution.frobenius k n p r = dualMap (Coordinate.frobenius k n p r) :=
  rfl

end Published3.Links.FrobeniusKernel
