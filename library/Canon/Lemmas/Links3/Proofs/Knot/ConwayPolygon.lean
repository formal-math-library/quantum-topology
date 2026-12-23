import Canon.Lemmas.Knot.ConwayKnotMutant
import Canon.Lemmas.Knot.DiagramUnique

/-!
# A polygon for the Conway knot

The polygon `Knot.ConwayKnotMutant.vertex` with fifty-six integer vertices, from which the mutation
between the Conway knot and the Kinoshita–Terasaka knot is read off, is a Conway knot.

## Main results

* `Published3.Links.ConwayPolygon.exists_isRounding`: the polygon has smooth roundings.
* `Published3.Links.ConwayPolygon.isConwayKnot_iff`: they are the Conway knot.
-/

open scoped Manifold
open Diagram IntPolygon Knot ConwayKnotMutant

namespace Published3.Links.ConwayPolygon

/-- The corners of the polygon can be rounded, in every scale. -/
theorem exists_isRounding {s : ℝ} (hs : 0 < s) :
    ∃ (r : ℝ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      IsRounding (fun _ : Fin 1 => vertices s vertex) L r := by
  obtain ⟨r, -, -, L, hL, -⟩ := Diagram.exists_isRounding (m := fun _ : Fin 1 => 55)
    (draws.injOn_polygonPoint hs) (fun p hp q hq hne he => by
      obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := draws.exists_passage hs hp.2 hq.2 hne he <;>
        refine ⟨by norm_num [Draws.mid], ?_⟩
      · exact Draws.polygonTurn_eq (u := vertex) _ _ ▸
          mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 (draws.crossing c).2.2.1)
      · rw [polygonTurn_swap, neg_ne_zero]
        exact Draws.polygonTurn_eq (u := vertex) _ _ ▸
          mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 (draws.crossing c).2.2.1))
    one_pos one_pos one_pos
  exact ⟨r, L, hL⟩

/-- **The polygon of the Conway knot.**  Let the smooth knot `L` round the corners of the polygon.
Then the Conway knots are the knots isotopic to `L`, up to direction. -/
theorem isConwayKnot_iff {s r : ℝ} (hs : 0 < s) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsRounding (fun _ : Fin 1 => vertices s vertex) L r)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsConwayKnot K ↔ K.IsotopicB L.toSphere ∨ K.IsotopicB L.toSphere.reverse := by
  have hr := hL.lt
  obtain ⟨o, ho⟩ := (draws.isDiagramOfPolygons hs).exists_isDiagramOf_of_isRounding hL
    fun p hp q hq hne he => by
      obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := draws.exists_passage hs hp.2 hq.2 hne he <;>
        exact ⟨by show 2 * r < 1 / 2; linarith, by show (1 : ℝ) / 2 < 1 - 2 * r; linarith⟩
  have h' : conwayKnotDiagram.IsDiagramOfSphere o L.toSphere := ⟨L, .refl _, ho⟩
  refine ⟨fun ⟨_, h⟩ => h.isotopicB_or_reverse h', ?_⟩
  rintro (h | h)
  · exact ⟨o, h'.of_isotopic h.symm⟩
  · exact ⟨⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
      fun k => !o.loopDir k⟩, (h'.reverse fun _ => rfl).of_isotopic h.symm⟩

end Published3.Links.ConwayPolygon
