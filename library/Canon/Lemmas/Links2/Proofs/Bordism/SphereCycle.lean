/-
The fundamental cycle of the sphere of the proofs and the official one.
-/
import Canon.Lemmas.FiniteGauge.CylinderSphere
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Published2.ClosedManifold.SphereCycle

/-!
# The fundamental cycle of the sphere

The proofs triangulate the sphere as the boundary of a standard simplex and take the singular chain
of this triangulation.  It is the official fundamental cycle of the sphere for that simplex, and the
official ones for other simplices are homologous to it.

## Main statements

* `Published2.Links.Bordism.sphereFundamentalCycle_eq`
* `Published2.Links.Bordism.exists_boundary_eq_sphereCycle_sub`
-/

namespace Published2.Links.Bordism

/-- The fundamental cycle of the sphere `Sⁿ` that the proofs use is, for every `n`, the official one
for the simplex with the vertices `Manifold.simplexVertex n`. -/
theorem sphereFundamentalCycle_eq (n : ℕ) :
    BordismB.ClosedOrientedManifold.sphere.fundamentalCycle n =
      ClosedManifold.sphereCycle (Manifold.simplexVertex n) (Manifold.surrounds_simplexVertex n)
        ((Manifold.det_simplexVertex_comp_succAbove_zero n).symm ▸ one_pos) :=
  (BordismB.FundamentalCycle.mk.injEq ..).mpr
    (Manifold.singularChain_sphereTriangulationOrientation n)

/-- The official fundamental cycle of the sphere for any simplex around the origin differs from the
one that the proofs use by a boundary. -/
theorem exists_boundary_eq_sphereCycle_sub {n : ℕ}
    (v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) (hv : Manifold.Surrounds v)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)) :
    ∃ w, AlgebraicTopology.singularChainBoundary _ (n + 1) w =
      BordismB.FundamentalCycle.chain (Y := BordismB.ClosedOrientedManifold.sphere n)
          (ClosedManifold.sphereCycle v hv hdet) -
        (BordismB.ClosedOrientedManifold.sphere.fundamentalCycle n).chain :=
  (BordismB.ClosedOrientedManifold.sphere.fundamentalCycle n).isFundamentalCycle
    |>.exists_boundary_eq_sub (ClosedManifold.sphereCycle v hv hdet).isFundamentalCycle

end Published2.Links.Bordism
