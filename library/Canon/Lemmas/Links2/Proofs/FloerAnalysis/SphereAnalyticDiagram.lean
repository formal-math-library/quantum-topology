import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly

/-!
# Diagrams with analytic data of the three-sphere

The proof that the minus complex of a knot is invariant has a name of its own for the diagrams with
analytic data of the three-sphere. They are the official diagrams with analytic data of this
oriented manifold. Their underlying diagrams are the pointed Heegaard diagrams of the three-sphere
in general position with a complex structure on the Heegaard surface.
-/

open HeegaardFloer FloerAnalysis.MinusLaws Metric

namespace Published2.Links.SphereAnalyticDiagram

/-- The diagrams of the proofs are the official diagrams with analytic data of the three-sphere with
its standard orientation. -/
theorem sphereDiagram_eq : SphereDiagram = AnalyticDiagram (Manifold.sphereOrientation 3) :=
  rfl

/-- Handlebodies `H₁` and `H₂` with circles `α` and `β` and a basepoint `w` come from a diagram of
the proofs exactly when they are an official pointed Heegaard diagram of the three-sphere, in
general position for some complex structure on the Heegaard surface. -/
theorem exists_sphereDiagram_iff {g : ℕ} {H₁ H₂ : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin (g + 1 - 1) → Circle → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {w : ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    (∃ D : SphereDiagram, D.genus = g ∧ D.lowerBody = H₁ ∧ D.upperBody = H₂ ∧
      (fun i => D.inclusion ∘ D.lower i) ≍ α ∧ (fun i => D.inclusion ∘ D.upper i) ≍ β ∧
      D.inclusion D.basepoint = w) ↔
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (ι : S → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β (fun _ => w) ι := by
  constructor
  · rintro ⟨D, rfl, rfl, rfl, hα, hβ, rfl⟩
    obtain rfl := eq_of_heq hα
    obtain rfl := eq_of_heq hβ
    exact ⟨D.Surface, inferInstance, inferInstance, inferInstance, D.inclusion, D.isDiagram⟩
  · rintro ⟨S, _, _, _, ι, hι⟩
    obtain ⟨D, h₁, h₂, h₃, h₄, hα, hβ⟩ :=
      FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram hι
    exact ⟨D, h₁, h₂, h₃, hα, hβ, h₄⟩

end Published2.Links.SphereAnalyticDiagram
