/-
The slides of the α-curves of the right piece of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.CurveSlides
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves
import Canon.Lemmas.FurtherProofs.BorderedGlue.Steps

/-!
# Slides of the α-curves of the right piece

An α-circle slides over another one, or an arc over a circle, off the closure of the chart at the
puncture and off a witness that serves both diagrams.  A property of right pieces follows such
slides when it passes to the curves before the slide from some position of the slid curves,
isotopic off that closure and the witness; slides can be undone, so this is enough for both
directions.

## Main definitions

* `FurtherProofs.BorderedGlue.alphaDiagram`: other α-curves in the diagram.
* `FurtherProofs.BorderedGlue.IsLowerSlide`: the slides.
* `FurtherProofs.BorderedGlue.IsLowerSlideInvariant`: invariance under them.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness AmbientIsotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}

/-- The diagram with the same surface, chart and β-circles and the α-curves `A`. -/
abbrev alphaDiagram {H : AnalyticBorderedDiagram W} (A : AlphaCurves H 1)
    (hx : A.Crosses (BetaCurves.self H)) : AnalyticBorderedDiagram W :=
  curvesDiagram A (BetaCurves.self H) hx

variable (L : AnalyticBorderedDiagram W.reverse) [NeZero L.genus] (H : AnalyticBorderedDiagram W)

/-- The points of the piece off the closure of the chart that lie over `Q`, and that closure. -/
def avoidSet (Q : Set (GluedSurface L H)) : Set H.Surface :=
  closure H.endChart.source ∪ (right L H).symm '' (Q \ fixedSide L H)

/-- `A` comes from the α-curves of `H` by one slide off `avoidSet L H Q`: of a circle over a
circle, off the arcs, or of an arc over a circle along the model annulus. -/
def IsLowerSlide (Q : Set (GluedSurface L H)) (A : AlphaCurves H 1) : Prop :=
  IsSlideOff (avoidSet L H Q) H.alpha H.arc A.alpha A.arc

variable (P : AnalyticBorderedDiagram W → Prop)

/-- `P` follows slides of the α-curves of the right piece: when every arc meets the closure of the
chart in a connected set and a witness serves the curves before and after the slide, some α-curves
isotopic to those after it off `avoidSet L H Q`, with β-circles isotopic to those of `H` off the
fixed side and `Q`, give a diagram from which `P` passes to `H`. -/
def IsLowerSlideInvariant : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H)) (A : AlphaCurves H 1)
    (hx : A.Crosses (BetaCurves.self H)), Q.Finite →
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower (gluedBased L H).upper →
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L (alphaDiagram A hx)).lower
      (gluedBased L H).upper →
    (∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) →
    (∀ i, IsPreconnected (range (H.arc i) ∩ closure H.endChart.source)) → IsLowerSlide L H Q A →
    ∃ (A' : AlphaCurves H 1) (B : BetaCurves H 1) (hx' : A'.Crosses B)
      (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (avoidSet L H Q)),
      (∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i)) ∧
      range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha) ∧
      (∀ j, Disjoint (range (B.beta j)) (closure H.endChart.source)) ∧
      IsSmoothCircleIsotopy (fixedSide L H ∪ Q) (fun j => right L H ∘ H.beta j)
        (fun j => right L H ∘ B.beta j) ∧
      (P (curvesDiagram A' B hx') → P H)

end FurtherProofs.BorderedGlue

end
