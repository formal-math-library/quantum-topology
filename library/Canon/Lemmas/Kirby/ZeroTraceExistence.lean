/-
Every knot in the 3-sphere has a 0-trace.
-/
import Canon.Kirby.ZeroTrace
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# Existence of 0-traces

Take a tube of the knot whose parallels do not link it; its rounded trace is a 0-trace.

## Main results

* `Kirby.exists_isZeroTrace`: every knot has a 0-trace.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- **Every knot in the 3-sphere has a 0-trace.** -/
theorem exists_isZeroTrace
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsZeroTrace K W o := by
  obtain ⟨T, -, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K fun _ => 0
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance, isManifold_roundedGluing T, o,
    isManifold_roundedGluing T, T, hlk 0, roundedTraceHomeomorph T, roundedBall T,
    roundedHandle T 0, fun p => rfl, fun q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1
      (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp.2), fun q hq => ?_, ho⟩
  refine isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h => hq.2 ?_
  exact ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

end Kirby

end
