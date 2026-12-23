/-
A push of a frame carried to another surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrameTransport
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Push

/-!
# Pushes of frames carried along

An orientation preserving diffeomorphism carries a width that serves for `a` turns to one of the
frame carried along, and the push to the push.  So the complex structure of the surface can be
chosen after the push.

## Main results

* `FloerTheory.NegativeDefinite.isPush_transport`: the width.
* `FloerTheory.NegativeDefinite.pushMap_transport`: the push.
-/

open scoped Manifold ContDiff Topology Real
open Set Function FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S] [RiemannSurface S']
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {t : ℕ} {F : TriangleFrame S t}
  (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) {a : ℕ} {w : ℝ}

/-- A width that serves for `a` turns serves for the frame carried along. -/
theorem isPush_transport (h : IsPush F a w) : IsPush (F.transport e hpos) a w where
  pos := h.pos
  le_radius := h.le_radius
  steep := by
    obtain ⟨L, hL, hs⟩ := h.steep
    refine ⟨L, fun k θ x hx hex => ?_, hs⟩
    obtain ⟨q, v, hq, hd, hev, hv⟩ := hL k θ x hx (e.injective hex)
    exact ⟨q, v, hq, hd, hev.fun_comp e, hv⟩

/-- The push of the frame carried along is the push carried along. -/
theorem pushMap_transport (h : IsPush F a w) (x : S) :
    (isPush_transport e hpos h).map (e x) = e (h.map x) := by
  have h' := isPush_transport e hpos h
  show bandShift (pushBand (F.transport e hpos) w) (fun s => 1 * (2 * π * pushTurns a s)) (e x) =
    e (bandShift (pushBand F w) (fun s => 1 * (2 * π * pushTurns a s)) x)
  by_cases hx : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ pushBand F w p = x
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.isBand.bandShift_apply _ hp,
      show e (pushBand F w p) = pushBand (F.transport e hpos) w p from rfl,
      h'.isBand.bandShift_apply _ hp]
    rfl
  · rw [bandShift_of_notMem _ fun p hp hpx => hx ⟨p, hp, hpx⟩,
      bandShift_of_notMem (G := pushBand (F.transport e hpos) w) _ (x := e x)
        fun p hp hpx => hx ⟨p, hp, e.injective hpx⟩]

end FloerTheory.NegativeDefinite

end
