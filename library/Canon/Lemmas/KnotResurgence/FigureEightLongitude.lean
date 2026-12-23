/-
A longitude of the figure-eight triangulation.
-/
import Canon.Lemmas.KnotResurgence.FigureEightQuads

/-!
# The figure-eight triangulation with its longitude

## Main results

* `TuraevViro.GluedTetrahedra.FigureEightQuads.attached_longitude`: the matrices of the longitude,
  with `det B = -2`.
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra.FigureEightQuads

open IdealExamples FigureEightCusp
open IndexExamples (periods)

/-- A longitude. -/
@[reducible] def longitudeLoop : figureEight.CuspLoop where
  n := 7
  step := ![(false, ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (true, ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)),
    (false, ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)),
    (true, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)),
    (false, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)),
    (true, ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide)),
    (false, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)),
    (true, ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- It has periods and meets each of its triangles once. -/
theorem longitudeLoop_spec :
    Function.Injective (fun i => ((longitudeLoop.step i).1, (longitudeLoop.step i).2 0)) ∧
      periods longitudeLoop.flux ≠ 0 := by
  refine ⟨by decide +kernel, ?_⟩
  simp +decide [periods, CuspLoop.flux, Fin.sum_univ_succ]

/-- The second edge and the longitude. -/
theorem attached_longitude : IsAttachedToTriangulation
    (!![2, 2; 2, -2] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 1; 1, -1] ![2, 0] := by
  refine ⟨_, inferInstance, quad sourceQuads, finTwoEquiv,
    longitudeLoop.relabel 1 fun t => shift (sourceQuads t), isOneCusped_quad _,
    isPeripheralCurve_relabel sourceQuads longitudeLoop_spec.1 longitudeLoop_spec.2,
    hasNeumannZagierRows_quad sourceQuads longitudeLoop finTwoEquiv
      (finTwoEquiv.trans (Equiv.swap false true)) 1 _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [CuspLoop.cornerCount, Fin.forall_fin_two, Fin.sum_univ_succ]

end TuraevViro.GluedTetrahedra.FigureEightQuads

end
