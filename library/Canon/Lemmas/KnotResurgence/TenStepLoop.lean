/-
A simple closed curve on the cusp of the figure-eight knot that passes two triangles twice.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.JoinedChords

/-!
# A curve of ten steps

The cusp of the figure-eight knot complement consists of eight triangles, so longer slopes pass some
of them more than once, in disjoint chords.  Here is one such curve.

## Main result

* `TuraevViro.GluedTetrahedra.FigureEightCusp.exists_isSimpleRealization_tenStepLoop`: it is simple.
-/

noncomputable section

open Set

namespace TuraevViro.GluedTetrahedra.FigureEightCusp

open IdealExamples

/-- A loop of ten steps on the cusp of the figure-eight knot. -/
@[reducible] def tenStepLoop : figureEight.CuspLoop where
  n := 9
  step := ![(false, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
    (true, ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)),
    (false, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (true, ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)),
    (false, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
    (true, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (false, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (true, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (false, ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)),
    (true, ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Its curve enters the triangles in the middles of their sides, but at a third of the side where
it enters a triangle that it passes twice. -/
def entry (i : Fin 10) : Ioo (0 : ℝ) 1 :=
  if i = 3 ∨ i = 5 then ⟨1 / 3, by norm_num, by norm_num⟩ else CuspLoop.half

/-- The points where it leaves the triangles before. -/
def exit (i : Fin 10) : Ioo (0 : ℝ) 1 :=
  if i = 2 ∨ i = 4 then ⟨1 / 3, by norm_num, by norm_num⟩ else CuspLoop.half

/-- **The loop of ten steps has a simple curve.** -/
theorem exists_isSimpleRealization_tenStepLoop :
    ∃ (x : _) (γ : Path x x), tenStepLoop.IsSimpleRealization γ := by
  refine CuspLoop.exists_isSimpleRealization_of_chords tenStepLoop entry exit (fun i => ?_)
    fun i j s s' hij h => ?_
  · have h1 : ∀ i : Fin 10, (i + 1 = 3 ∨ i + 1 = 5 ↔ i = 2 ∨ i = 4) := by decide
    have h2 : ∀ i : Fin 10, i = 2 ∨ i = 4 → figureEight.gluingPerm (tenStepLoop.step i).1
        ((tenStepLoop.step i).2 3) ((tenStepLoop.step i).2 1) = (tenStepLoop.step (i + 1)).2 1 := by
      decide +kernel
    by_cases h : i = 2 ∨ i = 4
    · rw [if_pos (h2 i h)]
      exact congrArg Subtype.val ((if_pos ((h1 i).2 h)).trans (if_pos h).symm)
    · have ha : (entry (i + 1) : ℝ) = 1 / 2 := congrArg Subtype.val (if_neg (mt (h1 i).1 h))
      have hb : (exit i : ℝ) = 1 / 2 := congrArg Subtype.val (if_neg h)
      rw [ha, hb]
      split_ifs <;> norm_num
  · have hv : (tenStepLoop.step i).2 0 = (tenStepLoop.step j).2 0 :=
      (CuspLoop.chordPoint_apply _ _ _ s' _).1.1
        (h ▸ (CuspLoop.chordPoint_apply _ _ _ s _).1.2 rfl)
    have h1 : ∀ i j : Fin 10, (tenStepLoop.step i).1 = (tenStepLoop.step j).1 →
        (tenStepLoop.step i).2 0 = (tenStepLoop.step j).2 0 →
          i = j ∨ i = 2 ∧ j = 4 ∨ i = 4 ∧ j = 2 ∨ i = 3 ∧ j = 5 ∨ i = 5 ∧ j = 3 := by
      decide +kernel
    have hs := s.2.1
    have hs1 := s.2.2
    rcases h1 i j hij hv with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    all_goals
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      simp [CuspLoop.chordPoint, entry, exit, CuspLoop.half] at e0 e1 e2 e3
      exfalso
      linarith

end TuraevViro.GluedTetrahedra.FigureEightCusp

end
