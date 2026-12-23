import Canon.Bridge.Proofs.Manifold.CupCube

/-!
# Cubes of classes of degree one modulo two

The condition `Canon.HasNonzeroCupCube X` on singular cochains modulo two says that a class of
degree one has a nonzero cube for the official cup product `AlgebraicTopology.cupProductB`.

## Main result

* `Published2.Links.CupCube.hasNonzeroCupCube_iff`
-/

namespace Published2.Links.CupCube

open AlgebraicTopology

/-- For every space, the condition on cochains holds exactly if some class `x` of the official
cohomology in degree one modulo two has `x ∪ x ∪ x ≠ 0` for the official cup product. -/
theorem hasNonzeroCupCube_iff (X : Type) [TopologicalSpace X] :
    Canon.HasNonzeroCupCube X ↔
      ∃ x : singularCohomologyB (ZMod 2) X (ZMod 2) 1,
        cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
          (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x ≠ 0 :=
  exists_cupProductB_cube_ne_zero_iff.symm

end Published2.Links.CupCube
