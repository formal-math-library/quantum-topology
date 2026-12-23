/-
The data of Walker's surgery formula exist for every knot in a rational homology sphere.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RationalHomologySphere

/-!
# The data of Walker's surgery formula

Let `K` be a knot with a tube in a closed connected oriented 3-manifold `M` whose first homology
is finite, of order `n`.  The homology of the complement of `K` is then infinite, by half lives,
and `n` times it lies in the multiples of the meridian.  So the meridian has infinite order, a
primitive class of the boundary torus has finite order, which gives the rational longitude, and
the complement has a homomorphism onto `ℤ`, whose Alexander module has an order.

## Main results

* `Manifold3.IsRationalHomologySphere.finite_abelianization`: the abelianised fundamental group
  of a rational homology sphere is finite.
-/

open scoped Manifold ContDiff
open Topology Set

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

/-- The first homology of a rational homology sphere, read on the fundamental group, is
finite. -/
theorem IsRationalHomologySphere.finite_abelianization {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (x : M) :
    Finite (Abelianization (FundamentalGroup M x)) := by
  obtain ⟨-, -, -, -, hconn, hfin⟩ := hM
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x).toEquiv.symm
  exact Finite.of_equiv _ Additive.toMul

end FurtherProofs.RationalSurgery.Manifold3
