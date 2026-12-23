/-
The pair below a critical point.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound

/-!
# The pair below a critical point

* `FurtherProofs.MonopoleKnot.gradient_blowDown_eq_zero_of_isTame`: the pair below a critical
  point is a zero of the gradient.
-/

open scoped ContDiff
open Manifold MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The pair below a critical point is a zero of the gradient. -/
theorem gradient_blowDown_eq_zero_of_isTame (hq : IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u)) {c : BlownUp Y}
    (hc : IsCriticalPoint he u q c) : gradient he u q c.blowDown = 0 := by
  by_cases hr : c.radius = 0
  · refine Prod.ext (congrArg (fun v : Tangent Y => v.1) hc.2) (funext fun y => ?_)
    have h1 : c.blowDown = (c.form, 0) := by rw [BlownUp.blowDown, hr, zero_smul]
    have h2 := diracOperator_smul (he := he) (u := u) c.form 0 hc.1.1.2 y
    rw [zero_smul, zero_smul] at h2
    simp [MonopoleFloer.gradient, h1, h2, apply_snd_eq_zero hq hu hn hc.1.1.1]
  · exact (blownGradient_eq_zero_iff hr hc.1.1.2).1 hc.2

end

end FurtherProofs.MonopoleKnot
