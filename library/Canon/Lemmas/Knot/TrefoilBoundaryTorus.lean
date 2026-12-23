/-
The boundary torus of the exterior of the trefoil knot is incompressible.
-/
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.Retract

/-!
# The boundary torus of a trefoil exterior

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.  For the tube `T` of the trefoil
knot `T(2, 3)` that twists `k` times relative to the Clifford torus, the exterior `E` of `T` is a
compact 3-manifold whose boundary, the set `TopManifold.boundary 3 E`, is a torus.

* `Knot.TorusKnotTube.isPi1Injective_boundary_exterior_two_three`: the boundary torus is
  injective on fundamental groups.
* `Knot.TorusKnotTube.isIncompressible_boundary_exterior_two_three`: the boundary torus is an
  incompressible surface of the exterior.
* `Surgery.Unknot.not_isPi1Injective_boundary_exterior`: for the unknot, the boundary torus of
  the exterior `x₂² + x₃² ≥ 1/2` of the great circle is not injective on fundamental groups.
-/

open Metric

namespace Knot.TorusKnotTube

/-- **The boundary torus of a trefoil exterior is injective on fundamental groups**, at every
base point: a loop on the torus that is null-homotopic in the exterior of the knot is
null-homotopic on the torus. -/
theorem isPi1Injective_boundary_exterior_two_three (h : Int.gcd 2 3 = 1) (k : ℤ) :
    Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥(tube 2 3 h k).exterior) := by
  intro x
  have : PathConnectedSpace ↥(TopManifold.boundary 3 ↥(tube 2 3 h k).exterior) :=
    (tube 2 3 h k).boundaryTorusHomeomorph.surjective.pathConnectedSpace
      (tube 2 3 h k).boundaryTorusHomeomorph.continuous
  exact FundamentalGroup.map_injective_of_path _ (PathConnectedSpace.somePath _ x)
    (injective_map_boundary_exterior_two_three h k)

/-- **The boundary torus of a trefoil exterior is incompressible**: a torus in a knot exterior
that no disc of the exterior compresses. -/
theorem isIncompressible_boundary_exterior_two_three (h : Int.gcd 2 3 = 1) (k : ℤ) :
    Manifold3.IsIncompressible (TopManifold.boundary 3 ↥(tube 2 3 h k).exterior) :=
  (isPi1Injective_boundary_exterior_two_three h k).isLoopContractible.isIncompressible_of_torus
    (tube 2 3 h k).isTopologicalManifold_exterior
    ⟨(tube 2 3 h k).boundaryTorusHomeomorph.symm⟩

end Knot.TorusKnotTube

namespace Surgery.Unknot

/-- For the unknot the boundary torus compresses: the boundary of the exterior
`x₂² + x₃² ≥ 1/2` of the great circle of the 3-sphere, a solid torus, is not injective on
fundamental groups, the group of the torus being `ℤ²` and that of the exterior `ℤ`. -/
theorem not_isPi1Injective_boundary_exterior :
    ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3
      ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  intro hinj
  obtain ⟨φ⟩ := isExterior_exterior.nonempty_torus_homeomorph_boundary
  obtain ⟨e₁⟩ := isExterior_exterior.nonempty_mulEquiv_fundamentalGroup_boundary (φ (1, 1))
  obtain ⟨e₂⟩ := nonempty_mulEquiv_fundamentalGroup
    (φ (1, 1) : ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  exact not_nonempty_mulEquiv_int_prod_int
    ⟨((e₂.symm.trans Subgroup.topEquiv.symm).trans
      ((MulEquiv.subgroupCongr (range_map_boundary_eq_top (φ (1, 1)))).symm.trans
        (MonoidHom.ofInjective (hinj (φ (1, 1)))).symm)).trans e₁⟩

end Surgery.Unknot
