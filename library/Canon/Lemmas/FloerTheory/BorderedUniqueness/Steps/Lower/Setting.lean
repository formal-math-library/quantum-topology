/-
The data of a band slide and what holds for its small band sums and waves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Statement

/-!
# The setting of a band slide

A band slide has neck bands off a witness and a band path from a circle `s`, not a left one, to an
α-circle `j`, off the fixed side.  A property of the slid lower circles and a wave holds eventually
when it holds at every narrow and low band sum that the witness serves and every small enough
positive wave.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsSlideSetting`: the data of a band slide.
* `FloerTheory.BorderedUniqueness.Lower.EventuallyHalved`: eventual properties of band sum and wave.
-/

open Set Filter HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (Q : Set (GluedSurface L H))
  (G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H) (s j : Fin (L.genus + H.genus))
  (ψ : ℝ × ℝ → GluedSurface L H) (u₀ w₀ δ : ℝ)

/-- **The data of a band slide.** -/
structure IsSlideSetting : Prop where
  /-- The witness is finite. -/
  finite : Q.Finite
  /-- It is a witness of the glued diagram. -/
  witness : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
    (gluedBased L H).upper
  /-- The bands are neck bands off it. -/
  bands : IsNeckBands L H Q G
  /-- The β-circles are off the chart at the puncture. -/
  beta : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)
  /-- The upper circles are off the zeros. -/
  zeros : ∀ k, G k (0, 0) ∉ circleSet (gluedBased L H).upper ∧
    G k (π, 0) ∉ circleSet (gluedBased L H).upper
  /-- The circle slid is not a left one. -/
  source : ∀ a, lowerIndex L H s ≠ .inl (.inl a)
  /-- It slides over an α-circle. -/
  target : ∃ a : Fin H.alphaCount, lowerIndex L H j = .inl (.inr a)
  /-- The band path. -/
  path : IsBandPath G (circleSet (gluedBased L H).upper) s j ψ u₀ w₀ δ
  /-- It is off the fixed side and the witness. -/
  path_off : Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q)
  /-- So is its window on the circle slid. -/
  window_off : ∀ x ∈ Icc (-δ) δ, G s (u₀ + x, 0) ∉ fixedSide L H
  /-- And the band of the α-circle. -/
  band_off : ∀ p : ℝ × ℝ, |p.2| < 1 → G j p ∉ fixedSide L H

/-- `P` holds eventually: at every band sum of small width and height that the witness serves, for
every small enough positive wave. -/
def EventuallyHalved
    (P : (A : AlphaCurves H 1) → A.Crosses (BetaCurves.self H) → ℝ → Prop) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
      IsBandSum G s j ψ u₀ w₀ ε η (slidLower A hx) →
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L (Glue.alphaDiagram A hx)).lower
        (gluedBased L H).upper →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), P A hx τ

variable {L H Q G s j ψ u₀ w₀ δ}

/-- Two eventual properties hold eventually together. -/
theorem EventuallyHalved.and
    {P P' : (A : AlphaCurves H 1) → A.Crosses (BetaCurves.self H) → ℝ → Prop}
    (h : EventuallyHalved L H Q G s j ψ u₀ w₀ P)
    (h' : EventuallyHalved L H Q G s j ψ u₀ w₀ P') :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ => P A hx τ ∧ P' A hx τ := by
  filter_upwards [h, h'] with ε he he'
  filter_upwards [he, he'] with η hn hn'
  exact fun A hx hs hw => (hn A hx hs hw).and (hn' A hx hs hw)

end FloerTheory.BorderedUniqueness.Lower

end
