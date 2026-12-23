import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation

/-!
# Triangulated spheres between empty manifolds

The boundary of a simplex triangulates the sphere of each positive dimension, as a bordism between
empty manifolds.

* `FurtherTheory.sphereBordism`: this triangulated bordism.
-/

noncomputable section

open DefectTQFT
open scoped Manifold ContDiff

namespace FurtherTheory

/-- The sphere of dimension `m + 1`, as a bordism between empty manifolds of dimension `m`, with
the triangulation by the boundary of a simplex. -/
def sphereBordism (m : ℕ) : BordismTriangulation (BordismB.sphere m)
    (EmptyModel.triangulation _) (EmptyModel.triangulation _) where
  toTriangulation := (Manifold.sphereTriangulation (m + 1)).mapHomeomorph
    (Manifold.ModelChange.homeomorph (EuclideanHalfSpace.expChart (m + 1)) _
      (Manifold.chartAt_mem_source_expChart (m + 1) _))
  isOfClass := (SphereModel.isOfClass_sphereTriangulation (m + 1)).map_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph (m + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) ∞)
  sign := (Manifold.sphereTriangulationOrientation (m + 1)).sign
  isFundamentalCycle := Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation (m + 1)
  inVertex v := v.elim0
  outVertex v := v.elim0
  strictMono_inVertex v := v.elim0
  strictMono_outVertex v := v.elim0
  inVertex_mem _ hs := hs.elim
  outVertex_mem _ hs := hs.elim
  inVertex_apply y := isEmptyElim ((EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty m)).toTriangulation.toHomeomorph y)
  outVertex_apply y := isEmptyElim ((EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty m)).toTriangulation.toHomeomorph y)

end FurtherTheory

end
