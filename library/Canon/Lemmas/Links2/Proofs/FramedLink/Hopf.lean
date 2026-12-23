import Canon.Lemmas.Links2.Proofs.StandardDiagram.HopfLink
import Canon.Published2.FramedLink.Standard
import Canon.RozanskyWitten.Proofs.RWKKT.Algebra.Presentations

/-!
# The Hopf link with framings zero

The Hopf link with framings zero of the proofs (`ConjectureProofs.RWKKT.hopfLinkZero`) is a closed
braid whose components have linking number `1`; the official Hopf link with framings `0` and `0`
(`Published2.FramedLink.hopf`) consists of two round circles with linking number `-1`.  They are
isotopic as framed links, for which the orientations of the components do not matter.

## Main results

* `hopfLinkZero_isotopicB`: the two framed links are isotopic.
* `hopfLink_isotopicB_reorient`: the first link is isotopic to the second with one circle reversed.
-/

open Knot

namespace Published2.Links.FramedHopf

/-- The mirror image of the Hopf link is the Hopf link with its second circle reversed. -/
theorem mirror_hopfLink : hopfLink.mirror = hopfLink.reorient ![false, true] := by
  have h : ∀ p, mirrorMap p = !₂[p 0, p 1, -p 2] := fun p => rfl
  refine Link.ext fun i t => ?_
  fin_cases i
  · refine (h (hopfCurve 0 t)).trans (?_ : _ = hopfCurve 0 t)
    ext j
    fin_cases j <;> simp [hopfCurve_zero, unknotCurve]
  · refine (h (hopfCurve 1 t)).trans (?_ : _ = hopfCurve 1 (-t))
    ext j
    fin_cases j <;> simp [hopfCurve_one, xzCircle]

/-- The closed braid with linking number `1` is isotopic to the official Hopf link with its second
circle reversed. -/
theorem hopfLink_isotopicB_reorient :
    Aarhus.hopfLink.IsotopicB (hopfLink.reorient ![false, true]) :=
  mirror_hopfLink ▸ HopfLink.hopfLink_isotopicB_mirror

/-- **The framed Hopf links agree**: that of the proofs is isotopic, as a framed link, to the
official one with both framings zero. -/
theorem hopfLinkZero_isotopicB :
    ConjectureProofs.RWKKT.hopfLinkZero.IsotopicB (Published2.FramedLink.hopf 0 0) := by
  refine ⟨Equiv.refl _, ![false, true], ?_, fun j => by fin_cases j <;> rfl⟩
  have h := hopfLink_isotopicB_reorient.reorient ![false, true]
  rwa [Link.reorient_reorient_self] at h

end Published2.Links.FramedHopf
