import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Published3.Knot.BoundaryTorus

/-!
# The boundary of a knot exterior as a torus

`Knot.Tube.boundaryTorusHomeomorph` parametrises the boundary of the exterior of a tube of a knot,
as a 3-manifold with boundary, by the torus.  The official homeomorphism has the boundary torus of
the tube as its target, for every component of a link.  For a knot the two targets are the same
points, and the two homeomorphisms have the same values.
-/

open scoped Manifold

namespace Published3.Links.BoundaryTorusHomeomorph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {K : Knot.Link (𝓡 3) M 1}

/-- **The boundary of a knot exterior as a torus.**  The boundary of the exterior of a tube of a
knot consists of the points of the boundary torus of the tube, and this identification carries the
homeomorphism of the proofs to the official one. -/
theorem exists_homeomorph_boundaryTorus (T : Knot.Tube K) :
    ∃ e : TopManifold.boundary 3 T.exterior ≃ₜ T.boundaryTorus 0,
      (∀ y, (e y : M) = ((y : T.exterior) : M)) ∧
        T.boundaryTorusHomeomorph.trans e = boundaryTorusHomeomorph T 0 := by
  refine ⟨T.boundaryTorusHomeomorph.symm.trans (boundaryTorusHomeomorph T 0), fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := T.boundaryTorusHomeomorph.surjective y
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  · ext1 x
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

end Published3.Links.BoundaryTorusHomeomorph
