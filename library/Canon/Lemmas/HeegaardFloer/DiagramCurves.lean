/-
The curves of an analytic diagram.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The curves of an analytic diagram

The curves of an analytic diagram cross each other and miss the basepoint.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.RationalGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- The circles of a diagram with analytic data form two crossing families of curves. -/
theorem crossing_families (D : AnalyticDiagram o) :
    CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
  DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩

/-- The basepoint is off the circles. -/
theorem basepoint_mem_offCurves (D : AnalyticDiagram o) :
    D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨fun i => (DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 i).1,
    fun i => (DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 i).2⟩

end FloerAnalysis.RationalGrading

end
