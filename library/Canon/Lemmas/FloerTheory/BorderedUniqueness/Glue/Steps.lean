/-
The elementary moves of the right piece of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems
import Canon.Lemmas.FloerApplications.Based.Isotopy.SmallMoves

/-!
# Elementary moves of the right piece

A property of right pieces that depends only on the circles as point sets and does not change
under small translates of the β-circles and small fingers at tangencies does not change under
isotopies.  The
two small moves are made on the glued surface by bands off the fixed side and off a finite
witness of the glued diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.IsRightNode`: systems with a witness.
* `FloerTheory.BorderedUniqueness.Glue.IsRangeInvariant`, `IsTranslateInvariant`,
  `IsFingerInvariant`: invariance under the elementary moves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily bandCurve)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- A system of the right piece crossing the glued lower circles for which `Q` is a witness. -/
structure IsRightNode (Q : Set (GluedSurface L H)) (c : Fin H.genus → Circle → GluedSurface L H) :
    Prop where
  /-- A system off the fixed side. -/
  system : IsRightSystem L H c
  /-- Crossing the glued lower circles. -/
  crosses : CrossesLower L H c
  /-- With the witness. -/
  witness : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower (upperWith L H c)

variable {L H} in
/-- The bordered diagram of a node. -/
abbrev IsRightNode.diagram {Q : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Q c) :
    AnalyticBorderedDiagram W :=
  rightDiagram h.system h.crosses

variable (P : AnalyticBorderedDiagram W → Prop)

/-- `P` depends only on the right circles as point sets. -/
def IsRangeInvariant : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
    (c c' : Fin H.genus → Circle → GluedSurface L H) (h : IsRightNode L H Q c)
    (h' : IsRightNode L H Q c'), range (range ∘ c) = range (range ∘ c') →
      (P h.diagram ↔ P h'.diagram)

/-- `P` does not see small translates of the right β-circles by the sine, along bands off the
fixed side and a witness. -/
def IsTranslateInvariant : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
    (G : Fin H.genus → ℝ × ℝ → GluedSurface L H), Q.Finite → IsBandFamily (fixedSide L H ∪ Q) G →
    ∀ h₀ : IsRightNode L H Q (bandCurve G 0),
      (∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower) →
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ h : IsRightNode L H Q (bandCurve G (c, 0)),
        (P h₀.diagram ↔ P h.diagram)

/-- `P` does not see small fingers of the right β-circles at a tangency with a lower circle. -/
def IsFingerInvariant : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
    (G : Fin H.genus → ℝ × ℝ → GluedSurface L H) (a : ℝ) (i₀ : Fin H.genus) (u₀ : ℝ) (q : ℝ → ℝ)
    (ρ : ℝ), Q.Finite → IsBandFamily (fixedSide L H ∪ Q) G →
    IsRightSystem L H (bandCurve G 0) →
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (upperWith L H (bandCurve G 0)) →
    FarFloer.Signs.IsTangencyAt G (fun _ u => a * Real.sin u)
      (fun i => (gluedBased L H).lower i ∘ Circle.exp) i₀ u₀ q ρ →
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (h₁ : IsRightNode L H Q (bandCurve G (-(c * a), 0)))
      (h₂ : IsRightNode L H Q (bandCurve G (c * a, 0))), (P h₁.diagram ↔ P h₂.diagram)

end FloerTheory.BorderedUniqueness.Glue

end
