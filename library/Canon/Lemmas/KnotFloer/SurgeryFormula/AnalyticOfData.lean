/-
Diagrams with analytic data from complex diagrams and data.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.Bridge

/-!
# Diagrams with analytic data from their parts

A complex Heegaard diagram with one basepoint whose complex structure has no non-constant sphere
through a generator, with data for nearly symmetric structures, is a diagram with analytic data on
the same surface, with the same circles, basepoint and data.  It is admissible when the diagram on
the abstract surface is.

## Main definitions

* `KnotFloer.SurgeryFormula.analyticDiagramOfData`: the diagram.

## Main results

* `KnotFloer.SurgeryFormula.isAdmissible_analyticDiagramOfData_iff`.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {S : Type} [tS : TopologicalSpace S]
  [cS : ChartedSpace ℂ S] [rS : RiemannSurface S] [nS : Nonempty S]
  {g : ℕ} {lower upper : Fin g → Circle → S} {w : S} {H₁ H₂ : Set M} {ι : S → M}
  (hc : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i : Fin (g + 1 - 1) => ι ∘ lower i)
    (fun i : Fin (g + 1 - 1) => ι ∘ upper i) (fun _ => ι w) ι)
  (hs : ∀ u v : ℂ → SymmetricProductSpace S g,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ lower) ∩ torus (range ∘ upper) → ∀ z, u z = u 0)
  {B : Set S} {V : Set (SymmetricProductSpace S g)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : ∃ J, IsNearlySymmetric (range ∘ lower) (range ∘ upper) B V η J)
  (hmeet : MeetsEveryRegion (range ∘ lower) (range ∘ upper) B) (hw : w ∈ B)
  (hV : Disjoint (closure V) (torus (range ∘ lower) ∪ torus (range ∘ upper)))

/-- The diagram with analytic data with the given parts. -/
def analyticDiagramOfData : AnalyticDiagram o where
  genus := g
  lowerBody := H₁
  upperBody := H₂
  Surface := S
  topology := tS
  chartedSpace := cS
  riemannSurface := rS
  nonemptySurface := nS
  inclusion := ι
  lower := lower
  upper := upper
  basepoint := w
  isDiagram := hc
  sphere_eq_const := hs
  marked := B
  nearDiagonal := V
  metric := η
  exists_isNearlySymmetric := hJ
  meetsEveryRegion := hmeet
  basepoint_mem_marked := hw
  disjoint_closure := hV

/-- It is admissible exactly when the diagram on the abstract surface is. -/
theorem isAdmissible_analyticDiagramOfData_iff :
    (analyticDiagramOfData hc hs hJ hmeet hw hV).IsAdmissible ↔
      Manifold3.IsAdmissibleDiagram (univ : Set S) lower upper {w} := by
  have key := Manifold3.isAdmissibleDiagram_image_iff hc.complexStructure.isEmbedding
    (S := univ) (b := {w}) (α := lower) (β := upper)
  rw [image_univ, hc.complexStructure.range_eq, image_singleton] at key
  exact key

end KnotFloer.SurgeryFormula

end
