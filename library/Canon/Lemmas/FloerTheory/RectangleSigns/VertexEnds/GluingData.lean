/-
The data of the pieces of a rectangle and a disc at an infinite end, and their direction.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Evaluations
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexHeight

/-!
# The data at an infinite end

A rigid rectangle and a disc at an infinite end are, in joined chart families, the zeros of two
pieces, the disc with a point where a form grows along it.  A sign directs the configuration for
given coordinates when, for all such data, that sign times a coordinate falls where the value of
the form grows, at the sections near the spliced one in norm (Ozsváth and Szabó, proof of Theorem
8.16, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.IsVertexData`: joined chart families, pieces, point and form.
* `FloerTheory.RectangleSigns.IsDirectedVertex`: the sign directs the configuration.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip EndomorphismPath)
open FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The rectangle `q` and the disc `u` as the zeros of pieces in joined chart families at the
height `h`, with a point `p₀` of the disc and a form `ℓ` that grows there as the disc is moved. -/
structure IsVertexData (j : Bool) (Ta Tb Tc Td : Set X) (x y z v w : X)
    (q : ℝ × C(closedBall (0 : ℂ) 1, X)) (u : C(closedBall (0 : ℂ) 1, X))
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (h c₀ ρ R : ℝ)
    (Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Bool → Set ((ℝ × ℝ) × X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {m : Bool → ℕ}
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (Fin (m k) → ℝ))
    (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  height_eq : q.1 = h + c₀
  le_height : 1 / 5 ≤ h
  abs_lt : |c₀| < bandRadius h
  joined : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R
  near : ∀ a ∈ strip, (a, stripForm u a) ∈ W (!j) ∧ ‖Ψ (!j) (a, stripForm u a)‖ ≤ ρ / 4
  punctures : C j = {0, h}
  punctures_disc : C (!j) = ∅
  rigid : m j = 0
  radius : ∀ k, (P k).coeff.radius = ρ / 2
  rectangle : ∀ a ∈ rectangleStrip h,
    stripForm q.2 (bandPoint h c₀ a) = Φ j (a, rep (P j).sol a)
  disc : ∀ a ∈ strip, stripForm u a = Φ (!j) (a, rep (P !j).sol a)
  lead_rectangle : ∀ a η, (P j).coeff.a a η =
    (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ • heightLead h (Φ j) J a (c₀, η)
  zero_rectangle : ∀ a η, (P j).coeff.b a η = (1 + c₀ * deriv (rectangleBandWeight h) a.2)⁻¹ •
    scaledZero (C j) (heightZero h (Φ j) J) a (c₀, η)
  lead_disc : ∀ a η, (P !j).coeff.a a η =
    TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) a (0, η)
  zero_disc : ∀ a η, (P !j).coeff.b a η =
    scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) a (0, η)
  column : ∃ col, (P j).IsNondegenerateWith col
  nondegenerate : (P !j).IsNondegenerate
  bijective : ∃ ξ : PuncturedSections d (hC j) p, IsBandSection h (Φ j) ρ c₀ (rep ξ) q.2 ∧
    (∀ a, ‖rep ξ a‖ ≤ ρ / 4) ∧
    heightMap (heightLead h (Φ j) J) (heightZero h (Φ j) J) (deriv (rectangleBandWeight h))
      (c₀, ξ) = 0 ∧
    Function.Bijective (fderiv ℝ (heightMap (hC := hC j) (p := p) (heightLead h (Φ j) J)
      (heightZero h (Φ j) J) (deriv (rectangleBandWeight h))) (c₀, ξ))
  point : p₀.1 ∈ Ioo (0 : ℝ) 1
  grows : ∃ w₀ > 0, HasDerivAt
    (fun s => ℓ (Ψ (!j) (p₀, stripForm u (frameMove j (frameMove j p₀ + (0, s)))))) w₀ 0

/-- The sign `σ` directs the configuration of the rectangle `q` and the disc `u` for the
coordinates `𝒞`: for all data at the end, near the members whose sections are near the spliced one
in norm, `σ` times a coordinate falls where the value of the form grows. -/
def IsDirectedVertex (j : Bool) {Ta Tb Tc Td : Set X} (x y z v w : X)
    (q : ℝ × C(closedBall (0 : ℂ) 1, X)) (u : C(closedBall (0 : ℂ) 1, X))
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k : RectangleClass Ta Tb Tc Td (bif j then w else x) y z (bif j then v else w)}
    (𝒞 : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))) (σ : ℤ) : Prop :=
  ∀ (h c₀ ρ R : ℝ) (Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ) (V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W : Bool → Set ((ℝ × ℝ) × X)) (C : Bool → Finset ℝ) (hC : ∀ k, IsSpaced (C k))
    (hC₀ : C (!j) = ∅) (m : Bool → ℕ)
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (Fin (m k) → ℝ))
    (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    IsVertexData j Ta Tb Tc Td x y z v w q u J K h c₀ ρ R Φ Ψ V W P p₀ ℓ →
    ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : rectangleModuli J k)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |a.1.1 - (h + c₀)| ≤ δ → ‖ζ‖ ≤ δ →
      EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)))
        (fun q' => glueVertex j T Ψ (q', stripForm a.1.2 (bandPoint h (a.1.1 - h) q')))
        (rectangleStrip h) →
      IsBandSection h (glueVertex j T Φ) ρ (a.1.1 - h)
        (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ))) a.1.2 →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, a.1.1 - h), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      ∃ c ∈ 𝒞, a ∈ c.1 ∧ ∃ N ∈ 𝓝 a,
        ContinuousOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        InjOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        ∀ b ∈ N, ∀ b' ∈ N,
          frameValue j T (Ψ !j) p₀ ℓ b'.1.2 < frameValue j T (Ψ !j) p₀ ℓ b.1.2 →
          (σ : ℝ) * c.2 b < σ * c.2 b'

end FloerTheory.RectangleSigns

end
