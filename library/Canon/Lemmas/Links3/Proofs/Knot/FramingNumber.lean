/-
The framing number of a component of a framed link is the self-linking number of the framed knot.
-/
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Knot.FramedComponent

/-!
# Framing numbers and self-linking numbers

`Canon.SpatialFramedLink.framingNumber` is the limit of the Gauss integrals of a component of period
one with its small shifts along the framing.  The official `Knot.FramedLink.IsSelfLinkingNumber`
relates a framed knot of period `2π` to the linking number with every small shift.  The two agree on
every component of every framed link of `ℝ³`.

## Main results

* `Published3.Links.framingNumber_eq_iff_isSelfLinkingNumber`: the two notions agree.
-/

noncomputable section

open Real Knot

namespace Published3.Links

/-- **Framing numbers are self-linking numbers.**  The framing number of the component `i` of the
framed link `F` is `z` exactly when `z` is the self-linking number of this component, taken with its
framing as a framed knot of period `2π`. -/
theorem framingNumber_eq_iff_isSelfLinkingNumber {F : Canon.SpatialFramedLink}
    {i : Fin F.numComponents} {z : ℤ} :
    F.framingNumber i = z ↔
      ((FramedLink.ofPeriodOneFramed F (Equiv.refl _)).component i).IsSelfLinkingNumber z := by
  have h : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity)
  set K := ((FramedLink.ofPeriodOneFramed F (Equiv.refl _)).component i).toPeriodOneFramed
  have hc : K.curve (0 : Fin 1) = F.curve i := funext fun t => congrArg (F.curve i) (h t)
  have hv : K.pushOff (0 : Fin 1) = F.pushOff i := funext fun ε => funext fun t =>
    congrArg (fun s => F.curve i s + ε • F.framing i s) (h t)
  have e : K.framingNumber (0 : Fin 1) = F.framingNumber i := by
    unfold Canon.SpatialFramedLink.framingNumber
    rw [hc, hv]
  exact (by rw [e] : F.framingNumber i = z ↔ K.framingNumber (0 : Fin 1) = z).trans
    (FramedLink.isSelfLinkingNumber_iff_framingNumber _).symm

end Published3.Links

end
