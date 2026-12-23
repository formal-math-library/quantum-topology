import Canon.Lemmas.FurtherNotions.PlaneDrawing.OfPlanar
import Canon.Lemmas.FurtherNotions.PlaneDrawing.PlanarOfDrawing
import Canon.FurtherNotions.Agreement.PlaneDrawing

/-!
# Planar multigraphs are the finite multigraphs with a drawing in the plane

The library calls a multigraph planar when it has a rotation system of Euler characteristic two on
each component (`Graph.IsPlanar`). In the literature a finite graph is planar when it can be drawn
in the plane without crossing edges (`FurtherNotions.HasPlaneDrawing`). Loops and parallel edges are
allowed, and the edges may be drawn as arbitrary curves.

## Main results

* `FurtherNotions.isPlanar_iff_hasPlaneDrawing`: the two notions agree.
-/

namespace FurtherNotions

variable {α β : Type*}

/-- **Planarity by rotation systems is planarity by drawings.** A multigraph is planar exactly when
it is finite and has a drawing in the plane in which no two edges cross. -/
theorem isPlanar_iff_hasPlaneDrawing {G : Graph α β} :
    G.IsPlanar ↔ G.vertexSet.Finite ∧ G.edgeSet.Finite ∧ HasPlaneDrawing G := by
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun ⟨hV, hE, ⟨P⟩⟩ => isPlanar_of_arcs hV hE P.injOn_point
    P.continuousOn_arc P.exists_isLink P.eq_of_arc_eq P.arc_ne_point⟩
  obtain ⟨point, arc, h1, h2, h3, h4, h5⟩ := exists_arcs_of_isPlanar h
  exact ⟨⟨point, arc, h1, h2, h3, h4, h5⟩⟩

end FurtherNotions
