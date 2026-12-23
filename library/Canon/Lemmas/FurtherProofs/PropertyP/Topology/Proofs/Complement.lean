/-
A closed curve on which the angle of the closed manifold of a knot has degree one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.FibreComplement

/-!
# The angle of the closed manifold of a knot

The angle of the closed manifold of a knot has degree one along a closed curve, so its connected
regular fibres do not separate the manifold.

## Main result

* `FurtherProofs.PropertyP.exists_hasDegree_closedAngle`
-/

noncomputable section

open Set Function Topology Complex
open Canon Canon.Sutured GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The angle of the closed manifold of a knot has degree one along a closed curve. -/
theorem exists_hasDegree_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    ∃ c, IsClosedCurve univ c ∧ HasDegree (closedAngle T φ) c 1 := by
  let c : ℝ → piece := fun t =>
    ⟨torusPoint (Circle.exp (2 * Real.pi * t)) (Circle.exp Real.pi) (Circle.exp Real.pi),
      slice_subset_piece (torusCoord_two _ _ _)⟩
  have hc : Continuous c := (continuous_torusPoint.comp (f := fun t : ℝ =>
    (Circle.exp (2 * Real.pi * t), Circle.exp Real.pi, Circle.exp Real.pi))
      (by fun_prop)).subtype_mk _
  refine ⟨fun t => (gluing T).inr (c t), ⟨(gluing T).continuous_inr.comp hc, fun t => ?_,
    fun _ => mem_univ _⟩, id, continuous_id, fun t => by simp, fun t => ?_⟩
  · have h : Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t) := by
      rw [mul_add, mul_one, Circle.periodic_exp]
    exact congrArg _ (Subtype.ext (by simp only [c, h]))
  · rw [closedAngle_inr T hX hT, torusCoord_zero, Circle.coe_exp]
    simp

end FurtherProofs.PropertyP

end
