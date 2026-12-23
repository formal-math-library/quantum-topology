/-
Diagrams from checked runs of triangle moves.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.PolygonChain.Drawing

/-!
# A diagram from a run

If checked steps in a finer unit move a polygon to one whose diagram a code is, the code is a
diagram of the knots rounding the polygon.

## Main results

* `Knot.PolygonChain.exists_isDiagramOfSphere_of_run_polygons`.
-/

open scoped Manifold
open Kirby.DualHandles

namespace Knot.PolygonChain

/-- **A diagram from a run**: if checked steps in a unit that is `c` times finer move the polygon
`l` to the polygon `u` in some order, and the code `D` is the diagram of `u` in every unit, then
`D` is a diagram of the knots rounding `l`. -/
theorem exists_isDiagramOfSphere_of_run_polygons {D : Diagram.PD} {m c : ℕ}
    {u : Fin (m + 1) → Point}
    (hD : ∀ s : ℝ, 0 < s →
      D.IsDiagramOfPolygons fun _ : Fin 1 => Diagram.IntPolygon.vertices s u)
    (hc : 0 < c) {steps : List Step} {l e : List IntPoint}
    (h₀ : (realLink (stateLists 1 [l])).Embedded)
    (hrun : run steps (scaleState c [l]) = some [e]) (hu : e.IsRotated (List.ofFn u))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l])) K) :
    ∃ o, D.IsDiagramOfSphere o K.toSphere := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink_scale hc
  rw [he] at hK h₀
  obtain ⟨-, hE, hclass⟩ := spec_of_run (n := 1) hs rfl h₀ hrun
  obtain ⟨o, hd⟩ := exists_isDiagramOfSphere_component_of_isDiagramOfPolygons hs hE (i := 0)
    (hD s hs) hu (hclass K hK)
  have hc' : K.toSphere.component 0 = K.toSphere := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  exact ⟨o, hc' ▸ hd⟩

end Knot.PolygonChain
