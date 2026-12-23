/-
Diagrams of knots are rigid.
-/
import Canon.Lemmas.FloerAnalysis.BP.Rigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Manifold.Orientation.Sphere

/-!
# Diagrams of knots are rigid

In a manifold whose maps to the circle have logarithms, such as the three-sphere, a diagram of a
knot with any number of pairs of basepoints is rigid: the points `z` filter, and no periodic
domain other than zero vanishes at all basepoints.

## Main results

* `FloerAnalysis.Diag.isRigid_of_isKnotDiagramOf`: rigidity, and with it admissibility.
* `FloerAnalysis.Diag.isRigid_of_isKnotDiagramOf_sphere`: knots of the three-sphere.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis

variable {D : PointedDiagram} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A diagram of a knot in a manifold whose maps to the circle have logarithms is rigid. -/
theorem isRigid_of_isKnotDiagramOf (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u)
    {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) Y 1} (hK : D.IsKnotDiagramOf o z K) :
    BP.IsRigid D (Set.finite_range z).toFinset := by
  have hz : Injective z := by
    obtain ⟨_, _, ι, -, h⟩ := hK
    exact Injective.of_comp (f := ι) h.isPointed.2.basepoint_injective
  refine ⟨fun P hP => ?_, fun P hP h0 => eq_zero_of_isKnotDiagramOf hY hK hP fun i =>
    h0 _ (by simp)⟩
  classical
  rw [show (Set.finite_range z).toFinset = Finset.univ.image z by ext; simp,
    Finset.sum_image fun _ _ _ _ h => hz h]
  exact sum_eq_zero_of_isKnotDiagramOf hY hK hP

/-- A diagram of a knot in the three-sphere, with any number of pairs of basepoints, is rigid. -/
theorem isRigid_of_isKnotDiagramOf_sphere
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (D : PointedDiagram)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) :
    BP.IsRigid D (Set.finite_range z).toFinset :=
  isRigid_of_isKnotDiagramOf isNull_sphere_three hK

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag
