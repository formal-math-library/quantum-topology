/-
Diagrams with analytic data carried along diffeomorphisms of the three-manifold.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward

/-!
# Diagrams carried along diffeomorphisms

An orientation preserving diffeomorphism carries a diagram with analytic data to one of the image
with the same surface, circles, basepoint and data.  So the two have the same generators, classes,
indices, paths and counts; only the `Spin^c` structures of the generators move, by the
diffeomorphism.

## Main definitions

* `FloerAnalysis.pushforwardDiagram D Φ hΦ`: the carried diagram.

## Main results

* `FloerAnalysis.spinGenerators_pushforwardDiagram`: its generators of a carried structure.
* `FloerAnalysis.isRelativeGrading_pushforwardDiagram_iff`: its relative gradings.
* `FloerAnalysis.holdsForGenericPath_pushforwardDiagram_iff`: its generic paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- The diagram carried along an orientation preserving diffeomorphism: the same surface with the
inclusion followed by the diffeomorphism. -/
def pushforwardDiagram (D : AnalyticDiagram o) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) : AnalyticDiagram o' where
  genus := D.genus
  lowerBody := Φ '' D.lowerBody
  upperBody := Φ '' D.upperBody
  Surface := D.Surface
  inclusion := Φ ∘ D.inclusion
  lower := D.lower
  upper := D.upper
  basepoint := D.basepoint
  isDiagram := D.isDiagram.map_diffeomorph Φ hΦ
  sphere_eq_const := D.sphere_eq_const
  marked := D.marked
  nearDiagonal := D.nearDiagonal
  metric := D.metric
  exists_isNearlySymmetric := D.exists_isNearlySymmetric
  meetsEveryRegion := D.meetsEveryRegion
  basepoint_mem_marked := D.basepoint_mem_marked
  disjoint_closure := D.disjoint_closure

variable (D : AnalyticDiagram o) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)

omit [CompactSpace Y] [CompactSpace Y'] in
/-- The carried diagram has the same genus. -/
theorem genus_pushforwardDiagram : (pushforwardDiagram D Φ hΦ).genus = D.genus := rfl

omit [CompactSpace Y] [CompactSpace Y'] in
/-- The generators of a carried structure in the carried diagram are those of the structure. -/
theorem spinGenerators_pushforwardDiagram {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ s s') :
    (pushforwardDiagram D Φ hΦ).spinGenerators s' = D.spinGenerators s := by
  ext x
  refine exists_congr fun p => and_congr Iff.rfl ?_
  exact isGeneratorSpinClass_image_iff Φ (x := D.inclusion ∘ p) hs

omit [CompactSpace Y] [CompactSpace Y'] in
/-- The relative gradings of the carried diagram are those of the diagram. -/
theorem isRelativeGrading_pushforwardDiagram_iff (G : Set D.Generator) (M : D.Generator → ℤ) :
    (pushforwardDiagram D Φ hΦ).IsRelativeGrading G M ↔ D.IsRelativeGrading G M :=
  Iff.rfl

omit [CompactSpace Y] [CompactSpace Y'] in
/-- The carried diagram has the same generic paths. -/
theorem holdsForGenericPath_pushforwardDiagram_iff (P : D.StructurePath → Prop) :
    (pushforwardDiagram D Φ hΦ).HoldsForGenericPath P ↔ D.HoldsForGenericPath P :=
  Iff.rfl

end FloerAnalysis

end
