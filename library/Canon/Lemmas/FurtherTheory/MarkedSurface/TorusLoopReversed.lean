/-
The loop on the punctured torus, run backwards.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.TestPaths

/-!
# The reversed loop on the punctured torus

The loop across two arcs of the punctured torus, run backwards, first leaves its triangle by the
side after the one by which it last enters it. So its cut edge takes the other sides of the first
and the last tile than the loop run forwards.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface.FurtherTheory

open BandTestPaths

/-- Across the second arc and back across the first. -/
def torusLoopReversed : CrossingPath torusSides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1, 0]
  exit := ![1, 0]
  entry := ![1, 0]
  label := ![1, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> first | decide | omega

end MarkedSurface.FurtherTheory

end
