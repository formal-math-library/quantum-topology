/-
The exterior of a tube of a link in the 3-sphere has a finite triangulation.
-/
import Canon.Lemmas.Knot.ExteriorCollarHeight
import Canon.Lemmas.Knot.ExteriorCollarLipschitz
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.Collar

/-!
# Link exteriors are triangulable

The exterior of a tube around a link with at least one component in the 3-sphere has a finite
triangulation.  In a stereographic chart from a point of the link the exterior is a compact region
of `ℝ³`, the tube gives a collar of its boundary tori with a collar coordinate of class `C¹`, and
such regions are triangulable (`TriangulationB.nonempty_of_collar`).

## Main results

* `Knot.Tube.nonempty_triangulation_exterior`: the exterior of a tube of a link in the 3-sphere
  has a finite triangulation.
* `Knot.Tube.exists_finite_cwComplex_exterior`: so it has a finite CW structure.
-/

open scoped Manifold

namespace Knot.Tube

variable {n : ℕ} [NeZero n]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of a tube around a link with at least one component in the 3-sphere has a finite
triangulation. -/
theorem nonempty_triangulation_exterior (T : Tube K) : Nonempty (TriangulationB ↥T.exterior) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨L, hL⟩ := T.exists_lipschitz_collarMap
  obtain ⟨τ⟩ := TriangulationB.nonempty_of_collar T.isCompact_image_flatChart_exterior
    T.continuousOn_collarMap T.injOn_collarMap T.isOpen_image_collarMap
    T.isOpen_union_image_collarMap T.collarMap_mem_iff T.contDiffOn_collarHeight
    T.collarHeight_collarMap hL
  obtain ⟨e⟩ := T.nonempty_exterior_homeomorph
  exact ⟨{ τ with toHomeomorph := τ.toHomeomorph.trans e.symm }⟩

/-- The exterior of a tube around a link with at least one component in the 3-sphere has a finite
CW structure. -/
theorem exists_finite_cwComplex_exterior (T : Tube K) :
    ∃ _ : Topology.CWComplex (Set.univ : Set ↥T.exterior),
      Topology.RelCWComplex.Finite (Set.univ : Set ↥T.exterior) := by
  obtain ⟨τ⟩ := T.nonempty_triangulation_exterior
  exact ⟨τ.cwComplex, τ.finite_cwComplex⟩

end Knot.Tube
