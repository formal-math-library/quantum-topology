/-
The square of the operator of a point on the three-torus.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.TorusHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThreeTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwoLifts

/-!
# A point on the three-torus

The two generators of the flat three-torus without perturbation are one flat connection with two
lifts of its bundle.  So the square of the operator of a point is the square of a real number.

## Main result

* `FurtherProofs.InstantonKnot.exists_muPoint_threeTorus`: the square of the operator of a point.
-/

open Module InstantonFloer.Admissible InstantonFloer.Admissible.TorusModel
open GaugeAnalysis.TwistedTorus

namespace FurtherProofs.InstantonKnot

/-- **The square of a point on the three-torus** is the square of a real number, and the homology
has dimension two. -/
theorem exists_muPoint_threeTorus :
    ∃ (a : FloerData threeTorus.orientation threeTorus.curve) (d : OrientationData a),
      finrank ℂ d.homology = 2 ∧ ∃ r : ℝ, ∀ x, d.muPoint (d.muPoint x) = (r : ℂ) ^ 2 • x := by
  let c := criticalPoint isGood
  have hs : parityTwist (c false).1.spin = (c true).1.spin := parityTwist_parityTwist circleLift
  have hc := bijective_criticalPoint isGood
  obtain ⟨d, hd⟩ := exists_muPoint_apply_apply (a := data isGood) (c := c true) (c' := c false)
    GaugeAnalysis.TorusParity.axisField rfl rfl rfl (fun h => by simpa using hc.1 h) (fun x => by
      obtain ⟨_ | _, rfl⟩ := hc.2 x
      exacts [.inr rfl, .inl rfl])
    (fun τ => ⟨isCompatible_parityTwist, fun h => hs ▸ isCompatible_parityTwist h⟩)
    (fun τ => ⟨fun h => hs ▸ isCompatible_parityTwist h, fun h => hs ▸ isCompatible_parityTwist h⟩)
    threeTorus.isTransverseCurve
  exact ⟨data isGood, d, FurtherNotions.InstantonFloer.finrank_homology_torus d, hd⟩

end FurtherProofs.InstantonKnot
