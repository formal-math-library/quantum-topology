/-
The knots of the exotic pair of traces, and traces with every framing.
-/
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.LinkPoly.JonesTable

/-!
# Existence of the knots and of their traces

The diagrams of `J(2, -3)` and of `P(3, -3, -8)` have one component, so each is a diagram of a
knot of the 3-sphere.  The rounded trace of a tube with linking number `n` is an `n`-trace.

## Main results

* `Kirby.ExoticTrace.exists_isDoubleTwist_two_neg_three`
* `Kirby.ExoticTrace.exists_isPretzel_three_neg_three_neg_eight`
* `Kirby.ExoticTrace.exists_isKnotTrace`
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

/-- A code with one component and some orientation is a diagram of a knot of the 3-sphere. -/
theorem exists_isDiagramOfSphere_of_numComponentsB_eq_one (P : Diagram.PD) (o : P.Orientation)
    (h : P.numComponentsB = 1) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      P.IsDiagramOfSphere o K := by
  obtain ⟨k, L, hL⟩ := Diagram.PD.exists_isDiagramOf P o
  obtain rfl : k = 1 := hL.numComponents_eq.symm.trans h
  exact ⟨L.toSphere, hL.toSphere⟩

set_option maxRecDepth 100000 in
/-- The diagram of `J(2, -3)` has one component. -/
theorem numComponentsB_doubleTwistDiagram_two_neg_three :
    (Knot.doubleTwistDiagram 2 (-3)).numComponentsB = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The pretzel diagram of `(3, -3, -8)` has one component. -/
theorem numComponentsB_pretzel_three_neg_three_neg_eight :
    (Diagram.pretzel [3, -3, -8]).numComponentsB = 1 :=
  -- the table of the arcs spares the kernel the evaluation of the tangle sums along every orbit
  ((Diagram.pretzel [3, -3, -8]).numComponents_eq_componentsOf
    (e := Diagram.PD.edgeOfTable _ [(1, 1), (6, 2), (3, 1), (1, 2), (2, 1), (0, 0), (0, 3), (2, 2), (13, 3), (1, 0),
    (1, 3), (5, 0), (4, 1), (0, 2), (6, 1), (4, 2), (5, 1), (3, 0), (3, 3), (5, 2), (2, 3), (4, 0), (4, 3), (13, 0),
    (7, 1), (3, 2), (0, 1), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1), (7, 0), (7, 3), (9, 2), (10, 1), (8, 0),
    (8, 3), (10, 2), (11, 1), (9, 0), (9, 3), (11, 2), (12, 1), (10, 0), (10, 3), (12, 2), (13, 1), (11, 0), (11, 3),
    (13, 2), (5, 3), (12, 0), (12, 3), (2, 0)])
    (by decide +kernel)).trans (by decide +kernel)

/-- **A knot `-5₂ = J(2, -3)` exists.** -/
theorem exists_isDoubleTwist_two_neg_three :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K :=
  let ⟨o⟩ := Diagram.PD.nonempty_orientation (Knot.doubleTwistDiagram 2 (-3))
  (exists_isDiagramOfSphere_of_numComponentsB_eq_one _ o
    numComponentsB_doubleTwistDiagram_two_neg_three).imp fun _ hK => ⟨o, hK⟩

/-- **A knot `P(3, -3, -8)` exists.** -/
theorem exists_isPretzel_three_neg_three_neg_eight :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K :=
  let ⟨o⟩ := Diagram.PD.nonempty_orientation (Diagram.pretzel [3, -3, -8])
  (exists_isDiagramOfSphere_of_numComponentsB_eq_one _ o
    numComponentsB_pretzel_three_neg_three_neg_eight).imp fun _ hK => ⟨o, hK⟩

/-- **Every knot has an `n`-trace for every integer `n`.** -/
theorem exists_isKnotTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (n : ℤ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (o : Manifold.Orientation (𝓡∂ 4) X), IsKnotTrace K n X o := by
  obtain ⟨T, -, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K fun _ => n
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  have := isManifold_roundedGluing T
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  refine ⟨(roundedGluing T).Space, inferInstance, (roundedTraceHomeomorph T).t2Space,
    inferInstance, inferInstance, o, ?_⟩
  refine isKnotTrace_iff.2 ⟨inferInstance, T, hlk 0, roundedTraceHomeomorph T, roundedBall T,
    roundedHandle T 0, fun p => rfl, fun q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1
      (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp.2), fun q hq => ?_, ho⟩
  refine isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h => hq.2 ?_
  exact ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

end Kirby.ExoticTrace

end
