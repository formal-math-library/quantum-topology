import Canon.Bridge.Proofs.Knot.BridgePlat.Position
import Canon.Lemmas.Links3.Proofs.Knot.RegularProjection

/-!
# The shadow of a knot of period one

The proof that knots of two bridges are plats projects a knot of period one to the plane `ℝ × ℝ` of
its first two coordinates. This is the official shadow of the same knot of period `2π`.

## Main results

* `Published3.Links.KnotShadow.shadowAt_eq`: the shadow of a knot of period one at the parameter `s`
  is the official shadow at `2πs`.
-/

open Real

namespace Published3.Links.KnotShadow

/-- **The shadow of a knot.** The shadow of a knot of period one at the parameter `s` is the pair of
coordinates of the official shadow, at the parameter `2πs`, of the same knot of period `2π`. -/
theorem shadowAt_eq (K : Canon.Knot) (e : Fin 1 ≃ Fin K.1.numComponents) (i : Fin 1) (s : ℝ) :
    Canon.BridgePlat.shadowAt K s =
      (LinkProjection.shadow (Knot.Link.ofPeriodOne K.1 e) i (2 * π * s) 0,
        LinkProjection.shadow (Knot.Link.ofPeriodOne K.1 e) i (2 * π * s) 1) := by
  simp only [← Canon.BridgePlat.shadow_component, ← Canon.BridgePlat.eq_component (e i),
    LinkProjection.shadow, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ two_pi_pos.ne']
  rfl

end Published3.Links.KnotShadow
