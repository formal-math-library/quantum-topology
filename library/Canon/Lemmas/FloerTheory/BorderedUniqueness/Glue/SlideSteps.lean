/-
The thin slide of the right piece of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore

/-!
# Thin slides of the right piece

The right β-circles are the circles before a slide of a frame that avoids the fixed side and a
finite witness of the glued diagram; the arc of the slide and the corners of the thin family are
off the glued lower circles.  A property of right pieces follows thin slides when, holding at the
core, it holds at some thin family; slides can be undone, so this is enough for both directions.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.IsThinSlideInvariant`: invariance under thin slides.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (P : AnalyticBorderedDiagram W → Prop)

/-- `P` follows some thin slide of the right β-circles along a frame off the fixed side and a
witness, when each thin family keeps the witness. -/
def IsThinSlideInvariant : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q K : Set (GluedSurface L H))
    (B : SlideFrame (GluedSurface L H) H.genus K), Q.Finite → fixedSide L H ∪ Q ⊆ K →
    ∀ h₀ : IsRightNode L H Q B.coreCurve,
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
        (circleSet (gluedBased L H).lower) →
      Disjoint (thinCorners B) (circleSet (gluedBased L H).lower) →
      (∀ ν η, IsThinParam B ν η → IsRightSystem L H (thinFamily B ν η) ∧
        IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
          (upperWith L H (thinFamily B ν η))) →
      ∃ (ν η : ℝ) (_ : IsThinParam B ν η) (h : IsRightNode L H Q (thinFamily B ν η)),
        (P h₀.diagram → P h.diagram)

end FloerTheory.BorderedUniqueness.Glue

end
