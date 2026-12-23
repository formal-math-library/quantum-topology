import Canon.Lemmas.Homfly.AxisStrands
import Canon.Published2.HomflyPicture

/-!
# Strands along the axes and the pictures of the Homfly relations

The framed strands `Homfly.AxisStrands.crossStrands`, `smoothStrands` and `twistStrands` have the
framed points of the official pictures of the skein relations: the positive and the negative
crossing, the oriented smoothing and the strand with curls.

## Main definitions

* `Published2.Links.Homfly.framedPoints S`: the framed points of strands.

## Main results

* `Published2.Links.Homfly.framedPoints_crossStrands_one`,
  `Published2.Links.Homfly.framedPoints_crossStrands_neg_one`: the crossings.
* `Published2.Links.Homfly.framedPoints_smoothStrands`: the smoothing.
* `Published2.Links.Homfly.framedPoints_twistStrands`: the strand with curls.
-/

open Set Homfly AxisStrands

namespace Published2.Links.Homfly

/-- The framed points of the curves of `S`, over all parameters. -/
def framedPoints {n : ℕ} (S : Strands n) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, framedPointsOn (S.curve i) (S.field i) univ

/-- **The strands of a positive crossing** have the framed points of the official positive
crossing. -/
theorem framedPoints_crossStrands_one :
    framedPoints (crossStrands 1 (.inl rfl)) = HomflyPicture.positiveCrossing := by
  ext q
  simp [framedPoints, crossStrands, HomflyPicture.positiveCrossing, positiveCrossing, overCurve_one,
    underCurve_one, Fin.exists_fin_two]

/-- **The strands of a negative crossing** have the framed points of the official negative
crossing. -/
theorem framedPoints_crossStrands_neg_one :
    framedPoints (crossStrands (-1) (.inr rfl)) = HomflyPicture.negativeCrossing := by
  ext q
  simp [framedPoints, crossStrands, HomflyPicture.negativeCrossing, negativeCrossing,
    overCurve_neg_one, underCurve_neg_one, Fin.exists_fin_two]

/-- **The strands of the smoothing** have the framed points of the official oriented smoothing. -/
theorem framedPoints_smoothStrands : framedPoints smoothStrands = HomflyPicture.smoothing := by
  ext q
  simp [framedPoints, smoothStrands, HomflyPicture.smoothing, orientedSmoothing, Fin.exists_fin_two]

/-- **The strand with `k` turns of its framing** has the framed points of the official strand with
`k` positive curls, for every integer `k`. -/
theorem framedPoints_twistStrands (k : ℤ) : framedPoints (twistStrands k) = HomflyPicture.curl k :=
  iUnion_const (twistedStrand k)

end Published2.Links.Homfly
