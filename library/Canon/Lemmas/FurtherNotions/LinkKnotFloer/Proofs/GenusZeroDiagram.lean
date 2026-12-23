/-
Lemmas only: a diagram with one generator of a knot that has a diagram without circles.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation

/-!
# Knots with a diagram without circles

A stabilisation turns a diagram without circles into one of genus one with one generator.

## Main results

* `FurtherNotions.LinkKnotFloer.exists_isKnotDiagramOf_subsingleton`: the diagram of genus one.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- A knot with a diagram without circles has a diagram of positive genus with one generator. -/
theorem exists_isKnotDiagramOf_subsingleton {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
    {K : Knot.Link (𝓡 3) Y 1}
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) (hg : D.genus = 0) :
    ∃ (E : PointedDiagram) (y : E.Surface), E.k = 1 ∧ E.IsKnotDiagramOf o (fun _ => y) K ∧
      E.IsAdmissible ∧ Subsingleton E.Generator := by
  have key : ∀ (g : ℕ) (α β : Fin (g + 1 - 1) → Circle → Y), g = 0 →
      Manifold3.IsKnotDiagram g 1 D.lowerBody D.upperBody α β ![D.inclusion D.basepoint]
        ![D.inclusion z] K → ∃ (E : PointedDiagram) (y : Fin E.k → E.Surface), E.k = 1 ∧
          E.genus = 1 ∧ E.IsKnotDiagramOf o y K ∧ E.IsAdmissible ∧ Subsingleton E.Generator := by
    rintro _ α β rfl h
    exact Grid.exists_isKnotDiagramOf_genus_one o h D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.injective_mfderiv
      D.isDiagram.complexStructure.range_eq
  have e : ∀ p : Y, (fun _ : Fin 1 => p) = ![p] := fun p => funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  obtain ⟨E, y, hk, -, hE, hadm, hsub⟩ := key _ _ _ hg (e _ ▸ e _ ▸ hK)
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  let i₀ : Fin E.k := ⟨0, hk ▸ one_pos⟩
  exact ⟨E, y i₀, hk, (funext fun i => congrArg y (Subsingleton.elim i₀ i) :
    (fun _ => y i₀) = y) ▸ hE, hadm, hsub⟩

end FurtherNotions.LinkKnotFloer

end
