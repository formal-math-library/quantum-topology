/-
The horospherical torus of a cusp is the boundary of its horoball neighbourhood.
-/
import Canon.Lemmas.Checks.Hyperbolic.HoroballNeighbourhoods
import Canon.Lemmas.Hyperbolic.Horotorus

/-!
# The boundary of a horoball neighbourhood

The embedded horoball neighbourhood of a cusp is an open subset of the manifold, and its boundary is
the image of the horosphere, the horospherical torus.

## Main results

* `Hyperbolic.CompleteStructure.frontier_horoballNeighbourhood`
-/

namespace Hyperbolic.CompleteStructure

/-- The boundary of the horoball neighbourhood of a cusp is its horospherical torus. -/
theorem frontier_horoballNeighbourhood {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {k : ℕ} {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : B.IsHoroballSystem g) (i : Fin k) :
    frontier (S.horoballNeighbourhood hg i) = S.horotorus hg i :=
  S.frontier_proj_image_horoball_of_isCuspHoroball
    (((Checks.HoroballNeighbourhoods.isHoroballSystem_iff B g).1 hg).isCuspHoroball i)

end Hyperbolic.CompleteStructure
