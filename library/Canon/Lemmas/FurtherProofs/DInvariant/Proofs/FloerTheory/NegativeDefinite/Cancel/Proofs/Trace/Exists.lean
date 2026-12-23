import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.OneTwo

/-!
# Traces of the twists of a tube

For every twist of a tube of a knot the surgery on the framed knot has a trace with a height of
one critical point, of index two, and the lines of a field of it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsTraceFlow.hasTwoHandles`: it is
  made of one two-handle. -/

open scoped Manifold ContDiff

open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {N N' : BordismB.ClosedOrientedManifold 3}

/-- The trace is made of one two-handle. -/
theorem IsTraceFlow.hasTwoHandles {τ : Circle × ℂ → N.carrier} {ψ : N.carrier → N'.carrier}
    {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V} {δ : ℝ}
    {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
    {e : ℂ × ℂ → V.carrier} {r : ℝ} (h : IsTraceFlow τ ψ V F δ Z L e r) :
    FloerAnalysis.HasTwoHandles V 1 := by
  refine ⟨F, fun x hx => ((h.isCriticalPoint_iff x).1 hx).symm ▸ h.morseIndexB_center, ?_⟩
  rw [show {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} = {e 0} from
    Set.ext h.isCriticalPoint_iff]
  exact Set.ncard_singleton _

/-- In terms of the tube: off the ascending disc the coordinates lie on the lines over it. -/
theorem IsTraceFlow.coord_eq_line_tube {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
    {ψ : N.carrier → N'.carrier} {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V}
    {δ : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
    {e : ℂ × ℂ → V.carrier} {r : ℝ} (h : IsTraceFlow (T.circleTube 0) ψ V F δ Z L e r)
    {p : ℂ × ℂ} (hp : p ∈ Metric.ball 0 r) (hp0 : p.1 ≠ 0) :
    e p = L (1 / 2 - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, T 0 (Complex.arg p.1, (‖p.1‖ : ℂ) * p.2)) := by
  refine (h.coord_eq_line p hp hp0).trans (congrArg (fun y => L (_, y)) ?_)
  have ha : Complex.arg (Canon.circleDir p.1 : ℂ) = Complex.arg p.1 := by
    rw [Canon.circleDir_coe hp0, ← Complex.ofReal_inv,
      Complex.arg_real_mul _ (inv_pos.2 (norm_pos_iff.2 hp0))]
  exact congrArg (fun a => T 0 (a, (‖p.1‖ : ℂ) * p.2)) ha

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
