import Canon.Lemmas.Grid.GridCurve

/-!
# The standard curves of a grid diagram and the link that it presents

`Grid.Diagram.gridCurve` is an explicit closed curve in `ℝ³` through the component of a column of a
grid diagram. `Grid.Diagram.PresentsAt` says which links have a grid diagram as a presentation,
through the condition `Grid.Diagram.IsGridCurve` on the curves that draw its picture. The explicit
curve satisfies this condition (`Grid.Diagram.isGridCurve_gridCurve`), and a link whose components
satisfy it is isotopic to the one made of the explicit curves. So the links that the diagram
presents are those isotopic to the link made of the explicit curves.

## Main results

* `Published.Links.GridCurve.presentsAt_iff`: the links presented by a grid diagram, in terms of the
  explicit curves.
* `Published.Links.GridCurve.isotopicB_of_isGridCurve`: curves that draw the picture are isotopic to
  the explicit ones.
-/

open scoped Manifold

namespace Published.Links.GridCurve

open Grid Grid.Diagram

variable {n l : ℕ} {G : Diagram n} {start : Fin l → Fin n}

/-- A link whose components draw different components of the picture of a grid diagram is isotopic
to the link made of the explicit curves through the same columns. -/
theorem isotopicB_of_isGridCurve (hstart : Function.Injective (G.comp ∘ start))
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (h : ∀ k, G.IsGridCurve (start k) (L k)) (h' : ∀ k, L' k = G.gridCurve (start k)) :
    L.IsotopicB L' :=
  isotopic_of_isGridCurve hstart h fun k => h' k ▸ isGridCurve_gridCurve G (start k)

/-- **`Grid.Diagram.gridCurve` draws the links of `Grid.Diagram.PresentsAt`.** A grid diagram
presents a link `K` of the 3-sphere, the `k`-th component through the column `start k`, exactly when
these columns are one on each component of the diagram and `K` is isotopic to the link of `ℝ³` whose
`k`-th component is the explicit curve `gridCurve` through the column `start k`. -/
theorem presentsAt_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.PresentsAt start K ↔ Function.Bijective (G.comp ∘ start) ∧
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
        (∀ k, L k = G.gridCurve (start k)) ∧ L.toSphere.IsotopicB K :=
  ⟨fun h => ⟨h.bijective, G.gridLink start h.bijective.1, fun _ => rfl, h.isotopic_gridLink⟩,
    fun ⟨hstart, L, hL, hK⟩ =>
      ⟨L, ⟨hstart, fun k => hL k ▸ isGridCurve_gridCurve G (start k)⟩, hK⟩⟩

end Published.Links.GridCurve
