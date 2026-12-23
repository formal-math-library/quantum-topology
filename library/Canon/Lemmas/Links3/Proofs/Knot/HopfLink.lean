import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.SharedLemmasB.Proofs.PeriodOneLinks
import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Published3.Knot.FramedUnknot
import Canon.Published3.Knot.PositiveHopfLink

/-!
# The positive Hopf link and the unknot with framing `-1`, in period one

The proofs on framed links use explicit curves of period one: a Hopf link of two unit circles and
a horizontal circle with a field that turns once around it. They are the positive Hopf link, up to
half a turn of the parameter of one circle, and the unknot with framing `-1`.

## Main results

* `Published3.Links.isIsotopic_positiveHopfLink`
* `Published3.Links.toPeriodOneFramed_framedUnknot_neg_one`
-/

open Real

namespace Published3.Links

/-- The two Hopf links consist of the same circles with the same directions: the first circles
agree, and the second ones differ by half a turn of the parameter. -/
theorem curve_hopfLink (t : ℝ) :
    Canon.HopfPair.hopfLink.curve (0 : Fin 2) t =
        positiveHopfLink.toPeriodOne.curve (0 : Fin 2) t ∧
      Canon.HopfPair.hopfLink.curve (1 : Fin 2) t =
        positiveHopfLink.toPeriodOne.curve (1 : Fin 2) (t + 1 / 2) := by
  refine ⟨rfl, ?_⟩
  change Canon.HopfPair.verticalCircle t = Knot.hopfCurve 1 (-(2 * π * (t + 1 / 2)))
  rw [show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
  ext j
  fin_cases j <;> simp [Canon.HopfPair.verticalCircle, Knot.hopfCurve, sub_eq_add_neg,
    -neg_add_rev]

/-- The Hopf link of period one is isotopic to the positive Hopf link. -/
theorem isIsotopic_positiveHopfLink :
    Canon.HopfPair.hopfLink.IsIsotopic positiveHopfLink.toPeriodOne := by
  refine ⟨Equiv.refl (Fin 2), .refl, ![.id, .shift (1 / 2)], fun (i : Fin 2) t => ?_⟩
  fin_cases i
  · exact (curve_hopfLink t).1
  · exact (curve_hopfLink t).2

/-- The horizontal circle with the once twisted field is the unknot with framing `-1`. -/
theorem toPeriodOneFramed_framedUnknot_neg_one :
    (framedUnknot (-1)).toPeriodOneFramed = Canon.CircleFraming.twistedUnknot := by
  have key : ∀ {L L' : Canon.Link} {f f' : ℝ → EuclideanSpace ℝ (Fin 3)} (h h'), L = L' → f = f' →
      (⟨L, fun _ => f, h⟩ : Canon.SpatialFramedLink) = ⟨L', fun _ => f', h'⟩ := by
    rintro L _ f _ h h' rfl rfl
    rfl
  refine key (f := fun t => turningField (-1) (2 * π * t)) (f' := Canon.CircleFraming.twistField)
    (framedUnknot (-1)).toPeriodOneFramed.isFraming _
    (congrArg Subtype.val SharedLemmasB.toPeriodOneKnot_unknot) (funext fun t => ?_)
  ext j
  fin_cases j <;> simp [turningField, Canon.CircleFraming.twistField, sq]

end Published3.Links
