/-
The unknot is solvable at every level.
-/
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.TopManifold.ThickCircle

/-!
# The unknot is solvable at every level

The zero surgery on the unknot is `S¹ × S²`, and `S¹ × D³` is a solution of every level for it:
its second homology vanishes, its interior embeds in `ℝ⁴` and its cup squares are zero.

## Main results

* `TopManifold.isH1Bordism_circle_prod_closedBall`: `S¹ × D³` is an `H₁`-bordism for `S¹ × S²`.
* `TopManifold.isSolution_circle_prod_closedBall`: `S¹ × D³` is a solution for `S¹ × S²`.
* `Knot.isSolvable_unknot_toSphere`: the unknot is solvable at every level.
-/

open CategoryTheory AlgebraicTopology Metric Topology Set SingularHomology

noncomputable section

namespace TopManifold

/-- The thickened circle `S¹ × D³` is an `H₁`-bordism with boundary `S¹ × S²`. -/
theorem isH1Bordism_circle_prod_closedBall :
    IsH1Bordism ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall)) := by
  have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
  exact ⟨isSpinFourManifold_circle_prod_closedBall, inferInstance,
    IsEmbedding.id.prodMap (IsEmbedding.inclusion sphere_subset_closedBall),
    range_circle_prod_sphere, bijective_integralH1_circle_prod_sphere⟩

/-- The thickened circle `S¹ × D³` is a solution of every level for its boundary `S¹ × S²`. -/
theorem isSolution_circle_prod_closedBall (m : ℕ) :
    IsSolution m ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall)) :=
  have := subsingleton_integralH2_circle_prod_closedBall
  isH1Bordism_circle_prod_closedBall.isSolution m

end TopManifold

namespace Knot

/-- The unknot is solvable at every level. -/
theorem isSolvable_unknot_toSphere (m : ℕ) : IsSolvable m unknot.toSphere := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact ⟨SphereTube.tube 0, _, _, _, _, _, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    Surgery.Unknot.isDehnSurgery_tube_zero, TopManifold.isSolution_circle_prod_closedBall m⟩

end Knot

end
