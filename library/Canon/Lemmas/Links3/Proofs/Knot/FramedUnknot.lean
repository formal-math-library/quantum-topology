import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Knot.TrivialLink
import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Published3.Knot.FramedUnknot

/-!
# The unknot with framing one

The round circle whose framing turns once around it is written in two ways: as the framed link
`Canon.CircleFraming.plusUnknot` of period one, and officially as `Published3.framedUnknot 1`, with
period `2π`.  `Knot.FramedLink.toPeriodOneFramed` reads framed links with period one.

## Main results

* `Published3.Links.FramedUnknot.toPeriodOneFramed_framedUnknot_one`: the two framed knots agree.
-/

open Real

namespace Published3.Links.FramedUnknot

/-- **The unknots with framing one agree**: the official one, read with period one, is the circle
with framing number one. -/
theorem toPeriodOneFramed_framedUnknot_one :
    (framedUnknot 1).toPeriodOneFramed = Canon.CircleFraming.plusUnknot := by
  have hl : Knot.unknot.toPeriodOne = Canon.Link.unlink 1 :=
    Knot.unlink_one_eq_unknot ▸ Knot.Link.toPeriodOne_unlink 1
  have hf (t : ℝ) : turningField 1 (2 * π * t) = Canon.CircleFraming.untwistedField t := by
    simp [turningField, Canon.CircleFraming.untwistedField, Canon.CircleFraming.twistField,
      Canon.Link.zReflection, sq]
  have key : ∀ (L : Canon.Link) (v : ℝ → EuclideanSpace ℝ (Fin 3)) (h₁ h₂),
      L = Canon.Link.unlink 1 → v = Canon.CircleFraming.untwistedField →
        (⟨L, fun _ => v, h₁⟩ : Canon.SpatialFramedLink) =
          ⟨Canon.Link.unlink 1, fun _ => Canon.CircleFraming.untwistedField, h₂⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ hl (funext hf)

end Published3.Links.FramedUnknot
