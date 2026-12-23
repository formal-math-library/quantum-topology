/-
Plane diagrams picturing a grid diagram agree with the knots that the grid diagram presents.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.PicturedKnot
import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridStart
import Canon.Lemmas.Grid.Torsion.BlockNormalForm

/-!
# Pictured grid diagrams and presented knots

A grid diagram of a knot is pictured by rounded plane diagrams whose vertical parts pass over the
horizontal ones.  The official notion says which knots of the 3-sphere the grid diagram presents.
They agree: a plane diagram that pictures the grid diagram is a diagram of exactly the knots that
the grid diagram presents, and the grid diagrams with such a picture are those presenting a knot.

## Main results

* `Published2.Links.Grid.presentsAt_iff_of_isPictured`: the knots of a picture.
* `Published2.Links.Grid.presentsAt_iff`: the presented knots in terms of pictures.
-/

open scoped Manifold ContDiff

open LowDimensionalTopology.GridPicture Grid

namespace Published2.Links.Grid

variable {n : ℕ} {G : Grid.Diagram n} {D : Diagram.PlaneDiagram 1}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- In a grid diagram that presents a knot every column has the full period. -/
theorem minimalPeriod_next_eq {i : Fin n} (h : Function.Bijective (G.comp ∘ ![i])) :
    Function.minimalPeriod G.next i = n := by
  refine LowDimensionalTopology.GridStart.minimalPeriod_of_sameCycle (fun a b => ?_) i
  obtain ⟨k, hk⟩ := h.2 (G.comp a)
  obtain ⟨l, hl⟩ := h.2 (G.comp b)
  exact G.comp_eq_comp_iff.1 (by rw [← hk, ← hl, Subsingleton.elim k l])

/-- A plane diagram that pictures a grid diagram is a diagram of exactly the knots which the grid
diagram presents: a knot of the 3-sphere is presented by the grid diagram, with any marked column,
if and only if it is isotopic to a knot of `ℝ³` with this plane diagram. -/
theorem presentsAt_iff_of_isPictured (hD : IsPictured G D) (i : Fin n) :
    G.PresentsAt ![i] K ↔
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        D.IsDiagramOf L ∧ L.toSphere.IsotopicB K := by
  constructor
  · intro h
    obtain ⟨E, hE, hL⟩ :=
      exists_isPicture_isDiagramOf_gridLink (minimalPeriod_next_eq h.bijective) h.bijective.1
    have hE' : IsPictured G E := ⟨i, minimalPeriod_next_eq h.bijective, hE⟩
    exact ⟨_, (hE'.planeIsotopic hD).isDiagramOf hL, h.isotopic_gridLink⟩
  · rintro ⟨L, hL, hLK⟩
    obtain ⟨start, h⟩ := (hD.presents hL).of_isotopic hLK
    have h' : G.PresentsAt ![start 0] K := by
      rwa [show (![start 0] : Fin 1 → Fin n) = start from
        funext fun k => by rw [Subsingleton.elim k 0]; rfl]
    exact h'.column i

/-- A knot is presented by a grid diagram, with any marked column, if and only if it has a plane
diagram that pictures the grid diagram. -/
theorem presentsAt_iff (i : Fin n) :
    G.PresentsAt ![i] K ↔
      ∃ D : Diagram.PlaneDiagram 1, IsPictured G D ∧
        ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          D.IsDiagramOf L ∧ L.toSphere.IsotopicB K := by
  refine ⟨fun h => ?_, fun ⟨D, hD, h⟩ => (presentsAt_iff_of_isPictured hD i).2 h⟩
  obtain ⟨D, hD⟩ := exists_isPictured (minimalPeriod_next_eq h.bijective)
  exact ⟨D, hD, (presentsAt_iff_of_isPictured hD i).1 h⟩

end Published2.Links.Grid
