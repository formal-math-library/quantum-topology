import Canon.Lemmas.Links2.HolomorphicPolygon.SmoothlyRegular
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleOnto

/-!
# Regular triangles in a chart family

In a chart family along a holomorphic triangle the triangle is a zero of the equation of the
proofs.  The triangle is smoothly regular exactly when the derivative of this equation at the
zero is onto.

## Main results

* `Published2.Links.HolomorphicPolygon.surjective_iff_isSmoothlyRegular`
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open FarFloer.ContactIndependence (scaleBy triangleSections)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
  {u : C(closedBall (0 : ℂ) 1, X)}
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u)
  (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
  (hf : Punctured.rep ξ₀ ∈ triangleSections d)
  (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm)

include hS hp hp' hc hu hξ₀ hf hF

/-- **Regular triangles.**  In a chart family along a holomorphic triangle the linearised equation
is onto exactly when the triangle is regular. -/
theorem surjective_iff_isSmoothlyRegular :
    Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀) ↔
      IsSmoothlyRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  have hpoly := (WhitneyPolygon.isSmoothTriangle_iff Tα Tβ Tγ K x y v u
    fun z hz => hS.sq z (ball_subset_puncturedTriangle hz)).1 hu
  refine ⟨fun h => ⟨hpoly, fun η hη hηc => ?_⟩, fun h f => ?_⟩
  · have hM : ∀ q ∈ openStrip, ((0 : triangleTargetSubmodule d) : ℝ × ℝ → Fin d → ℂ) q =
        -stripSource (triangleRep Φ K (Punctured.rep ξ₀)) K
          (fun z => (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z))) q := fun q hq => by
      rw [stripSource, indicator_of_mem hq]
      exact (neg_eq_zero.2 ((congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans
        (smul_zero _))).symm
    obtain ⟨-, ξ, hξ, hξη⟩ := exists_deformation_of_surjective hS hp hp' hc hu hξ₀ hf hF
      (E := Unit) (M := fun _ => 0) (N := fun _ _ => 0)
      (fun _ => ⟨0, (map_zero _).symm, hM⟩)
      (fun f => (h f).imp' (fun w => ((), w)) fun w hw => (zero_add _).trans hw) hη hηc
    exact ⟨ξ, hξ, fun z hz => (hξη z hz).trans (add_zero _)⟩
  · have hM : ∀ e : EuclideanSpace ℝ (Fin 0),
        (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) e
          =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => -(Punctured.scale {0} q •
          (triangleRep Φ K (Punctured.rep ξ₀)).coframe q (scaleBy (conj (stripRate q))
            (K (stripPoint q) (diskExtension u (stripPoint q)))
              (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u (stripPoint q))))) := fun e => by
      filter_upwards [Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))] with q hq
      exact hq.trans (neg_eq_zero.2 ((congrArg _ ((congrArg _ (map_zero _)).trans
        (map_zero _))).trans (smul_zero _))).symm
    obtain ⟨⟨e, w⟩, hw⟩ := surjective_of_exists_deformation hS hp hp' hc hu hξ₀ hf hF
      (E := EuclideanSpace ℝ (Fin 0)) (M := 0) (N := fun _ _ => 0) hM (fun η hη hηc => by
        obtain ⟨ξ, hξ, hξη⟩ := h.2 η hη hηc
        exact ⟨0, ξ, hξ, fun z hz => (sub_zero _).trans (hξη z hz)⟩) f
    exact ⟨w, by simpa using hw⟩

end Published2.Links.HolomorphicPolygon

end
