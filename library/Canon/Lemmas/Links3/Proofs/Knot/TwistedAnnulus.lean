import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Published3.Knot.TwistedAnnulus

/-!
# The boundary of a band with one full twist

Some proofs use the link `Knot.bandLink`, the oriented boundary of a band that turns once around the
unit circle. A quarter turn about the axis of the circle carries the official annulus
`Published3.twistedAnnulus (-1)`, with one left-handed full twist, to this band, and its oriented
boundary to the link, up to the numbers of the two components and the starting points of the
curves. So the two links are equivalent.
-/

open Real

namespace Published3.Links.TwistedAnnulus

/-- The first component of the link of the proofs is the second component of the official link,
turned about the axis. -/
theorem bandLink_zero (t : ℝ) :
    Knot.bandLink 0 t = Knot.rotZ (π / 2) (twistedAnnulusBoundary (-1) 1 (t + π / 2)) := by
  have h : twistedAnnulusBoundary (-1) 1 (t + π / 2) = bandCurve (-1) (-(1 / 2)) (-(t + π / 2)) :=
    rfl
  have h' : Knot.bandLink 0 t = Knot.bandPoint (cos t) (-sin t) (1 / 2) := rfl
  rw [h, h', Knot.rotZ_apply]
  ext j
  fin_cases j <;>
    simp [bandCurve, Knot.bandPoint, cos_add_pi_div_two, sin_add_pi_div_two, -neg_add_rev]

/-- The second component of the link of the proofs is the first component of the official link,
turned about the axis. -/
theorem bandLink_one (t : ℝ) :
    Knot.bandLink 1 t = Knot.rotZ (π / 2) (twistedAnnulusBoundary (-1) 0 (t - π / 2)) := by
  have h : twistedAnnulusBoundary (-1) 0 (t - π / 2) = bandCurve (-1) (1 / 2) (t - π / 2) := rfl
  have h' : Knot.bandLink 1 t = Knot.bandPoint (cos t) (sin t) (-1 / 2) := rfl
  rw [h, h', Knot.rotZ_apply]
  ext j
  fin_cases j <;>
    simp [bandCurve, Knot.bandPoint, cos_sub_pi_div_two, sin_sub_pi_div_two, neg_div, -neg_sub]

/-- **The boundary of the twisted band** is the official oriented boundary of the annulus with one
left-handed full twist, up to an isotopy and the numbers of the components. -/
theorem equivalent_bandLink : (twistedAnnulusBoundary (-1)).Equivalent Knot.bandLink := by
  refine ⟨Equiv.swap 0 1, (Knot.Link.isotopic_rotZ _ (π / 2)).trans
    (Knot.Link.isotopic_shift ![π / 2, -(π / 2)] fun i t => ?_)⟩
  fin_cases i
  · exact bandLink_zero t
  · exact (bandLink_one t).trans (by rw [sub_eq_add_neg]; rfl)

end Published3.Links.TwistedAnnulus
