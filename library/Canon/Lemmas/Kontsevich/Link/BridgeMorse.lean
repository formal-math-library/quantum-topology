/-
The Kontsevich integral of a Morse link converges and is the integral of its link picture.
-/
import Canon.Lemmas.Kontsevich.Link.Bridge
import Canon.Lemmas.Kontsevich.Link.PictureOfKnot
import Canon.Lemmas.Kontsevich.Link.PresentsMorseLike
import Canon.Lemmas.Kontsevich.Link.WordIntegrable

/-!
# The Kontsevich integral of a Morse link and of its link picture

* `LinkPicture.Presents.integral_term_eq`: the part of each degree of the Kontsevich integral
  of a link is that of a link picture of a Morse link that presents it.
* `Kontsevich.LinkInvariance.isConvergent_of_isMorse`: the Kontsevich integral of a Morse link
  converges.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The part of each degree of the Kontsevich integral of a link is that of a link picture
that presents it. -/
theorem LinkPicture.Presents.integral_term_eq {L : Link3 k} {M : LinkPicture k}
    (hP : M.Presents L) (hM : M.IsMorseLike) (m : ℕ) : integral.term L m = M.term m := by
  obtain ⟨P, φ, s, hs⟩ := LinkPicture.presents_iff.1 hP
  exact hs.integral_term_eq fun w hw hD => hM.integrableOn_wordIntegrand w hw hD

/-- The Kontsevich integral of a Morse link converges: the integrand of the coefficient of a
chord diagram without isolated chord is integrable over the decreasing sequences of regular
levels. -/
theorem isConvergent_of_isMorse {L : Link3 k} (hL : L.IsMorse) : integral.IsConvergent L := by
  obtain ⟨M, hP⟩ := exists_linkPicture_presents hL
  have hM := hP.isMorseLike hL
  obtain ⟨P, φ, s, hs⟩ := LinkPicture.presents_iff.1 hP
  exact fun m D hD => hs.integrableOn_integrand
    (fun w hw hD' => hM.integrableOn_wordIntegrand w hw hD') D hD

end LinkInvariance

end Kontsevich

end
