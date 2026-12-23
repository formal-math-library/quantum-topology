/-
The path of triangles round the puncture of a torus.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.TestPaths

/-!
# Round the puncture of the torus

The loop round the puncture of the once-punctured torus crosses each of the three arcs near both
of its ends, and turns the same way in each triangle.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface.FurtherTheory

open BandTestPaths

/-- Once round the puncture: six crossings, always turning the same way. -/
def torusPuncture : CrossingPath torusSides 6 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := ![0, 1, 0, 1, 0, 1, 0]
  exit := ![0, 1, 2, 0, 1, 2]
  entry := ![0, 1, 2, 0, 1, 2]
  label := ![0, 1, 2, 0, 1, 2]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> first | decide | simp at h

end MarkedSurface.FurtherTheory

end
