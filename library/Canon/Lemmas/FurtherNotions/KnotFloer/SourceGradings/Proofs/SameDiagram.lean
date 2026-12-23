/-
The diagram of an oriented three-manifold determines the knot of a second basepoint.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameDiagram

/-!
# The knot of a marked diagram

Two knots with the same diagram over the Heegaard surface of an analytic diagram are isotopic.

## Main results

* `FurtherNotions.KnotFloer.exists_isotopic_of_isKnotDiagram`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **The diagram determines the knot.** -/
theorem exists_isotopic_of_isKnotDiagram {w z : D.Surface} {K K' : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion w) (fun _ => D.inclusion z) K)
    (hK' : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion w) (fun _ => D.inclusion z) K') :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      Φ '' range (K 0) = range (K' 0) := by
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have h := D.isDiagram.complexStructure
  exact FloerAnalysis.MOV.exists_isotopic_of_isKnotDiagram (M := M)
    (FloerAnalysis.Grid.isSmoothHeegaardSplitting_of_isEmbedding h.isHeegaardSplitting h.contMDiff
      h.isEmbedding h.injective_mfderiv h.range_eq) hK hK'

end FurtherNotions.KnotFloer

end
