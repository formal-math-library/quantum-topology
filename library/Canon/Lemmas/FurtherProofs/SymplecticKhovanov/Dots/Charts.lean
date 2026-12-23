/-
Straight chart families and positive coordinates for discs with a condition on the centre.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition

/-!
# Charts for discs with a condition on the centre

For gluing, a disc with a condition is written in a chart family in which the function of the
condition is affine where the centre lies, so that the condition becomes linear.  The discs with
the condition of index three are a one-manifold; the coordinates are the values of a form at a
point of the section, and those whose border has the sign one orient it.

## Main definitions

* `SeidelSmith.PointCondition.IsStraightenedAt`: the function is affine in the chart family.
* `SeidelSmith.PointCondition.IsPositiveAt`, `SeidelSmith.PointCondition.positiveCoordinates`: the
  coordinates of the discs with the condition that have the sign one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep evalBorder)
open FarFloer.Signs (coordinate)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} (h : PointCondition d X)

/-- In the chart family the function is affine on the ball over the point `q`. -/
def IsStraightenedAt (c : ℂ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ) (q : ℝ × ℝ)
    (L : (Fin d → ℂ) →L[ℝ] ℂ) : Prop :=
  ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (q, w) ∈ h.source ∧ h.toFun (Φ (q, w)) = c + L w

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {a a' : ↥(Tα ∩ Tβ)}

/-- Near the disc `w` with the condition the function `f` is the value of a form at a point of the
section, in some chart family at some time; with the two equations of the condition the form
completes the linearised equation to a bijection, and the border of the three has the sign one. -/
def IsPositiveAt (o : CoherentOrientation 𝒥 Tα Tβ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ) (φ : WhitneyClass Tα Tβ (a : X) a')
    (f : h.members J c φ → ℝ) (w : h.members J c φ) : Prop :=
  ∃ (τ : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (ξ : StripSections d p) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R ∧ IsSectionOf Φ ρ ξ (translate τ w.1) ∧
      p₀ ∈ HeegaardFloer.strip ∧
      (Function.Bijective fun v : StripSections d p =>
        (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v,
          h.form (stripForm w.1 centre)
            (GLUB.fibreDeriv Φ (centre - (0, τ), CR.rep ξ (centre - (0, τ)))
              (CR.rep v (centre - (0, τ)))),
          ℓ (CR.rep v p₀))) ∧
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
        ((h.border (memberRep Φ (fun _ => J) (CR.rep ξ)) (centre - (0, τ))).append
          (evalBorder p₀ ℓ)) = 1 ∧
      f =ᶠ[𝓝 w] fun w' => coordinate Ψ p₀ ℓ τ w'.1

/-- The coordinates of the discs with the condition that are positive on their domain. -/
def positiveCoordinates (o : CoherentOrientation 𝒥 Tα Tβ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ) (φ : WhitneyClass Tα Tβ (a : X) a') :
    Set (Set (h.members J c φ) × (h.members J c φ → ℝ)) :=
  {f | IsOpen f.1 ∧ ContinuousOn f.2 f.1 ∧ InjOn f.2 f.1 ∧
    ∀ w ∈ f.1, h.IsPositiveAt o p J c φ f.2 w}

end SeidelSmith.PointCondition
