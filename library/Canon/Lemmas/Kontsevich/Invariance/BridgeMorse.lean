/-
The Kontsevich integral of a Morse knot converges and is the integral of its picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.Bridge
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot

/-!
# The Kontsevich integral of a Morse knot and of its picture

* `Kontsevich.Invariance.integral_term_eq_of_presents`: the part of each degree of the
  Kontsevich integral of a knot is that of a picture of a Morse knot that presents it.
* `Kontsevich.Invariance.isConvergent_of_isMorse`: the Kontsevich integral of a Morse knot
  converges.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The part of each degree of the Kontsevich integral of a knot is that of a picture
that presents it. -/
theorem integral_term_eq_of_presents {K : Knot3} {M : Picture} (hP : M.Presents K)
    (hM : M.IsMorseLike) (m : ℕ) : integral.term K m = M.term m := by
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 hP
  exact hs.integral_term_eq fun w hw hD => hM.integrableOn_wordIntegrand w hw hD

/-- The Kontsevich integral of a Morse knot converges: the integrand of the coefficient of
a chord diagram without isolated chord is integrable over the decreasing sequences of regular
levels. -/
theorem isConvergent_of_isMorse {K : Knot3} (hK : K.IsMorse) : integral.IsConvergent K := by
  obtain ⟨M, hP, hM, -⟩ := exists_picture_presents hK
  obtain ⟨s, hs⟩ := Picture.presents_iff.1 hP
  exact fun m D hD => hs.integrableOn_integrand
    (fun w hw hD' => hM.integrableOn_wordIntegrand w hw hD') D hD

end Invariance

end Kontsevich

end
