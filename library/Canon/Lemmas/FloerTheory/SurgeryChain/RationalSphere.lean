/-
Homeomorphic closed 3-manifolds are rational homology spheres together.
-/
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Rational homology spheres and homeomorphisms

Being a rational homology sphere asks for the topology of a closed 3-manifold and for the
finiteness of its first homology, which is functorial in the space.

## Main results

* `Manifold3.isRationalHomologySphere_iff_of_homeomorph`: homeomorphic spaces with atlases
  modelled on `ℝ³` are rational homology spheres together.
-/

open scoped Manifold

noncomputable section

namespace Manifold3

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Homeomorphic manifolds are rational homology spheres together. -/
theorem isRationalHomologySphere_iff_of_homeomorph (e : M ≃ₜ N) :
    IsRationalHomologySphere (𝓡 3) M ↔ IsRationalHomologySphere (𝓡 3) N := by
  let φ := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e)).toLinearEquiv.toEquiv
  constructor <;> rintro ⟨hdim, hT, hC, -, hconn, hfin⟩
  · exact ⟨hdim, e.t2Space, e.compactSpace, inferInstance,
      e.surjective.connectedSpace e.continuous, Finite.of_equiv _ φ⟩
  · exact ⟨hdim, e.symm.t2Space, e.symm.compactSpace, inferInstance,
      e.symm.surjective.connectedSpace e.symm.continuous, Finite.of_equiv _ φ.symm⟩

end Manifold3

end
