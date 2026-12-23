/-
The curves of a diagram of a knot, its generators, and coherent systems of orientations.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Orientations on the diagrams of a knot

The curves of a Heegaard diagram are two crossing families of smooth circles.  So there are finitely
many generators, the tori can be framed, and as nearly symmetric structures are tamed off the set
`V`, every diagram of a knot has a coherent system of orientations.

## Main results

* `FurtherNotions.KnotFloer.exists_circles`: the circles.
* `FurtherNotions.KnotFloer.finite_generators`: the generators.
* `FurtherNotions.KnotFloer.nonempty_coherentOrientation`: coherent systems exist.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation CurveFamily
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

omit [Nonempty S] in
/-- The curves of a diagram of a knot are two crossing families of smooth circles. -/
theorem exists_circles (hD : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    ∃ la lb : Fin d → Circle → S, a = range ∘ la ∧ b = range ∘ lb ∧ IsCurveFamily la ∧
      IsCurveFamily lb ∧ Crosses la lb ∧
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => la k (Circle.exp θ)) ∧
      ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => lb k (Circle.exp θ) := by
  obtain ⟨H₁, H₂, α, β, ι, -, hc, ha, hb⟩ := hD
  have h := hc.complexStructure
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  obtain ⟨h₁, h₂, h₁₂⟩ := DiagramClasses.isCurveFamily_and_crosses hc hl
  refine ⟨la, lb, funext fun k => ?_, funext fun k => ?_, h₁, h₂, h₁₂, fun k => ?_, fun k => ?_⟩
  · rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ h.isEmbedding.injective]
    rfl
  · rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ h.isEmbedding.injective]
    rfl
  · exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp h.isEmbedding
      h.contMDiff h.injective_mfderiv (fun u => (hl k u).1) (hc.lower_isSmoothEmbedding k)).1
  · exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp h.isEmbedding
      h.contMDiff h.injective_mfderiv (fun u => (hl k u).2) (hc.upper_isSmoothEmbedding k)).1

/-- A diagram of a knot has finitely many generators. -/
theorem finite_generators (hD : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    Finite ↥(torus a ∩ torus b) := by
  obtain ⟨la, lb, rfl, rfl, h₁, h₂, h₁₂, -⟩ := exists_circles hD
  exact (FloerAnalysis.finite_generators h₁ h₂ h₁₂).to_subtype

/-- **Coherent systems of orientations exist** for every diagram of a knot and every triple. -/
theorem nonempty_coherentOrientation (hD : IsKnotFilteredComplex.IsDiagramOf a b w z K)
    (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    Nonempty (CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V η J}
      (torus a) (torus b)) := by
  obtain ⟨la, lb, rfl, rfl, h₁, h₂, h₁₂, ha, hb⟩ := exists_circles hD
  obtain ⟨F, hF⟩ := exists_framedTori h₁ h₂ h₁₂ ha hb
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := hT
  exact Orientation.nonempty_coherentOrientation hF fun J hJ =>
    isTamedPath_of_isNearlySymmetricPathFor hdiag hg h₁ h₂ ha hb hVT hJ

end FurtherNotions.KnotFloer
