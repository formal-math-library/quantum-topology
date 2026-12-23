/-
Invariance under band slides of the lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.PieceMap

/-!
# Band slides

A property of right pieces follows band slides when, along every band path of neck bands off the
fixed side and a witness, it passes from the diagrams of the small band sums back to the diagram.
The slides of α-circles and of arcs over α-circles reduce to these.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsBandSlideInvariant`: invariance under band slides.
-/

open Set Filter HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1}

/-- `P` follows band slides: for neck bands off a witness `Q` with the upper circles off their
zeros, and a band path from the circle `s`, not a left one, to the α-circle `j` off the fixed side,
`P` passes back from every small band sum that `Q` serves. -/
def IsBandSlideInvariant (L : AnalyticBorderedDiagram W.reverse)
    (P : AnalyticBorderedDiagram W → Prop) : Prop :=
  ∀ (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
    (G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H), Q.Finite →
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower (gluedBased L H).upper →
    IsNeckBands L H Q G →
    (∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) →
    (∀ k, G k (0, 0) ∉ circleSet (gluedBased L H).upper ∧
      G k (π, 0) ∉ circleSet (gluedBased L H).upper) →
    ∀ (s j : Fin (L.genus + H.genus)) (a : Fin H.alphaCount),
      (∀ a, lowerIndex L H s ≠ .inl (.inl a)) → lowerIndex L H j = .inl (.inr a) →
    ∀ (ψ : ℝ × ℝ → GluedSurface L H) (u₀ w₀ δ : ℝ),
      IsBandPath G (circleSet (gluedBased L H).upper) s j ψ u₀ w₀ δ →
      Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q) →
      (∀ x ∈ Icc (-δ) δ, G s (u₀ + x, 0) ∉ fixedSide L H) →
      (∀ p : ℝ × ℝ, |p.2| < 1 → G j p ∉ fixedSide L H) →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
        IsBandSum G s j ψ u₀ w₀ ε η (slidLower A hx) →
        IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L (Glue.alphaDiagram A hx)).lower
          (gluedBased L H).upper →
        P (Glue.alphaDiagram A hx) → P H

end FloerTheory.BorderedUniqueness.Lower

end
