/-
The H-triangulation of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FigureEight
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Mirror

/-!
# The H-triangulation of the figure-eight knot

The three tetrahedra of `FurtherTheory.figureEightHTriangulation` triangulate the 3-sphere with one
vertex, and the edge between the last two vertices of the central tetrahedron is the figure-eight
knot.

## Main results

* `FurtherTheory.isOneVertexHTriangulation_figureEightHTriangulation`
-/

open scoped Manifold

namespace FurtherTheory

/-- Any two tetrahedra of the H-triangulation of the figure-eight knot are joined by glued sides. -/
theorem isLinked_figureEightHTriangulation :
    TriangulationSigns.IsLinked figureEightHTriangulation := by
  have h : ∀ t : Fin 3, Relation.ReflTransGen
      (fun a b : Fin 3 => ∃ i, (figureEightHTriangulation.partner (a, i)).1 = b) t 0 ∧
      Relation.ReflTransGen
        (fun a b : Fin 3 => ∃ i, (figureEightHTriangulation.partner (a, i)).1 = b) 0 t := by
    intro t
    fin_cases t
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single ⟨1, rfl⟩, .single ⟨2, rfl⟩⟩
    · exact ⟨.single ⟨3, rfl⟩, .single ⟨3, rfl⟩⟩
  exact fun t t' => (h t).1.trans (h t').2

/-- **The H-triangulation of the figure-eight knot**: the three glued tetrahedra are a one-vertex
H-triangulation of the 3-sphere with any knot isotopic to the figure-eight knot, which is the edge
between the last two vertices of the central tetrahedron. -/
theorem isOneVertexHTriangulation_figureEightHTriangulation
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    figureEightHTriangulation.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) K
      (figureEightHTriangulation.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩) :=
  TriangulationSigns.isOneVertexHTriangulation_figureEight isLinked_figureEightHTriangulation
    (TriangulationSigns.isGluedPair_figureEight (Knot.Link.IsotopicB.refl _)) hK

end FurtherTheory
