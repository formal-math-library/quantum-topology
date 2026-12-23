/-
A second meridian of the figure-eight triangulation.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.Lemmas.KnotResurgence.FigureEightRows

/-!
# Two parallel meridians of the figure-eight triangulation

* `sideLoop`: the short loop moved by one strip of the cusp, with its corner counts.
* `isCombinatorialFlattening_sideLoop`: it has the flattenings of the short loop.
* `oneLoopInvariant_sideLoop`: it gives the one-loop invariant of the short loop.
-/

noncomputable section

open Finset Matrix

namespace TuraevViro.GluedTetrahedra.FigureEightCusp

open IdealExamples

/-- The loop of two steps next to the short loop. -/
@[reducible] def sideLoop : figureEight.CuspLoop where
  n := 1
  step := ![(false, ofValues ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)),
    (true, ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The corner counts of the second loop. -/
theorem cornerCount_sideLoop (t : Bool) (j : Fin 3) :
    sideLoop.cornerCount t j = if t then ![0, 0, 1] j else ![0, 0, -1] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;>
    simp +decide

/-- The flattenings along the two loops are the same. -/
theorem isCombinatorialFlattening_sideLoop (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening sideLoop f ↔
      figureEight.IsCombinatorialFlattening shortLoop f := by
  refine and_congr Iff.rfl (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
  have p := h1 false
  have q := h1 true
  have r := h2 (figureEight.edge false ⟨{0, 1}, rfl⟩)
  simp [edgeCount_figureEight, Fin.sum_univ_three] at p q r
  simp [cornerCount_sideLoop, cornerCount_shortLoop, Fin.sum_univ_three]
  omega

/-- The exponents with the row of the second edge replaced by that of a loop. -/
theorem gluingMatrix_loop (L : figureEight.CuspLoop) (j : Fin 3) (i t : Bool) :
    figureEight.gluingMatrix edgeRows secondRow (fun _ => L) j i t =
      if i then L.cornerCount t j else (if t then ![1, 0, 2] j else ![2, 1, 0] j) := by
  cases i
  · refine (congrFun (Function.extend_apply' (f := secondRow) _ _ _ ?_) t).trans ?_
    · rintro ⟨k, hk⟩
      exact absurd hk (by simp [secondRow])
    · show (figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j : ℤ) = _
      rw [(edgeCount_figureEight t j).1]
      cases t <;> fin_cases j <;> rfl
  · exact congrFun (secondRow.injective.extend_apply _ _ (0 : Fin 1)) t

/-- The second loop gives the one-loop invariant of the short loop, at all shapes. -/
theorem oneLoopInvariant_sideLoop (z : Bool → ℂ) (f : Bool → Fin 3 → ℤ) :
    figureEight.oneLoopInvariant edgeRows secondRow (fun _ => sideLoop) z f =
      figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop) z f := by
  simp only [oneLoopInvariant, Fintype.prod_bool]
  rw [det_two (ι := figureEight.Tet) finTwoEquiv, det_two (ι := figureEight.Tet) finTwoEquiv]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
  simp [Matrix.mul_diagonal, gluingMatrix_loop, cornerCount_sideLoop, cornerCount_shortLoop]
  left
  ring

end TuraevViro.GluedTetrahedra.FigureEightCusp

end
