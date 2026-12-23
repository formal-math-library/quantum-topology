/-
Push-offs of the components of framed links of period one and of period `2π`.
-/
import Canon.Lemmas.Links3.Proofs.Knot.FramedLinks
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Published3.Knot.PushOff

/-!
# Push-offs of framed links

Some proofs shift the components of framed links of period one along their framings, by
`Canon.SpatialFramedLink.pushOff`.  Under the bijection
`Published3.Links.FramedLinks.framedLink_agreement` with the official framed links, of period `2π`,
this is the push-off `Published3.FramedLink.pushOff` along the field, by the same multiple.

## Main results

* `Published3.Links.FramedLinks.pushOff_agreement`: the two push-offs agree.
* `Published3.Links.FramedLinks.pushOff_eq`: the same, starting from a framed link of period one.
-/

noncomputable section

open Real Knot

namespace Published3.Links.FramedLinks

/-- **Push-offs.** The push-off of a component of a framed link of period one is that of the
official framed link, run with period one. -/
theorem pushOff_agreement {n : ℕ} (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (ε t : ℝ) :
    K.toPeriodOneFramed.pushOff i ε t = Published3.FramedLink.pushOff K i ε (2 * π * t) := rfl

/-- Every push-off of a framed link of period one is one of the official framed link that runs the
same components with period `2π`. -/
theorem pushOff_eq (F : Canon.SpatialFramedLink) (i : Fin F.numComponents) (ε t : ℝ) :
    F.pushOff i ε t = Published3.FramedLink.pushOff
      (.ofPeriodOneFramed F (Equiv.refl _)) i ε (2 * π * t) :=
  have h := (inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0) t).symm
  congrArg₂ (fun x y => x + ε • y) (congrArg (F.curve i) h) (congrArg (F.framing i) h)

end Published3.Links.FramedLinks
