/-
The difference of two systems of orientations in terms of their ratio.
-/
import Canon.HeegaardFloer.OrientationClass
import Canon.Lemmas.FurtherTheory.OrientationSystems.Classes

/-!
# The difference of two systems of orientations

A homomorphism of the maps to the circle is the difference of two systems when its value at a map
is their ratio over every class whose domain is dual to the map.

## Main results

* `FurtherTheory.OrientationSystems.hasOrientationDifference_iff`: the difference by ratios.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Manifold3
open scoped Manifold ContDiff

namespace FurtherTheory.OrientationSystems

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- **The difference by ratios**: its value at a map to the circle is the ratio over every compared
class whose domain is dual to the map. -/
theorem hasOrientationDifference_iff (hg : 0 < D.genus) {or or₂ : D.Orientations}
    {G : Set D.Generator} {δ : C(M, Circle) →* ℤˣ} :
    AnalyticDiagram.HasOrientationDifference or or₂ G δ ↔
      ∀ x ∈ G, ∀ (φ : DiskClass D x x) (P : M → ℤ) (θ : C(M, Circle)), D.IsComparedClass x φ →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => P (D.inclusion p)) →
        HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) P (fun y => (θ y : ℂ)) → ratio or or₂ φ = δ θ := by
  refine forall₂_congr fun x _ => forall₃_congr fun φ P θ => forall_congr' fun _ => ?_
  have hdom : (∀ p : D.Surface, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ
        (P (D.inclusion p))) ↔
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => P (D.inclusion p)) := by
    refine ⟨fun h p hp n => ?_, fun h p hp => (h p hp _).2 rfl⟩
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hpa hpb hn (h p hp),
      fun hn => hn ▸ h p hp⟩
  rw [hdom]
  refine forall₂_congr fun _ _ => ⟨fun h => ?_, fun h J hJ r hr b hb => ?_⟩
  · obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hg φ
    exact ratio_eq_of_sign hg hJ hr hb (h J hJ r hr b hb)
  · rw [← h]
    exact hasSignRatio_ratio hg or or₂ φ J r hJ hr b hb

end FurtherTheory.OrientationSystems
