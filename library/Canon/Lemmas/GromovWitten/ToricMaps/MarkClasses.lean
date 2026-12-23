/-
The tangent lines at the marked points of fixed maps do not depend on the numbers of the graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.RenumberedClasses
import Canon.Lemmas.GromovWitten.ToricMaps.NormalClass
import Canon.Lemmas.GromovWitten.ToricMaps.Renumber

/-!
# The marked points of maps whose graph is numbered anew

New numbers for the graph of a map to a toric threefold change neither the weights of the torus at
the ends of the edges nor the Euler class of the tangent lines at a marked point.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering.endWeight_speed`
* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering.pullback_eulerClass_markBundle`
-/

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (Renumbering endWeight)

variable {X : ToricTriangulation} {V V' E E' : Type} {n : ℕ} {Γ : X.MapGraph V E n}
  {Γ' : X.MapGraph V' E' n} {ρ : Renumbering V E V' E'} {u : Fin 3 → ℂ}

namespace IsRenumbering

variable (hρ : IsRenumbering ρ Γ Γ')

include hρ

/-- New numbers do not change the weights at the image of a vertex. -/
theorem weight_vertex (v : V) : Γ'.weight u (ρ.vertex v) = Γ.weight u v := by
  rw [weight, hρ.place, weight]

/-- New numbers do not change the weights at the ends of the edges. -/
theorem endWeight_speed (s : E × Bool) :
    endWeight (Γ'.speed u) (ρ.newEnd s) = endWeight (Γ.speed u) s := by
  have h : Γ'.ends (ρ.newEnd s).1 (ρ.newEnd s).2 = ρ.vertex (Γ.ends s.1 s.2) :=
    hρ.slotVertex (.inl s)
  rw [MapGraph.endWeight_speed, MapGraph.endWeight_speed, h, hρ.weight_vertex]
  exact congrArg₂ (fun i (d : ℕ) => Γ.weight u _ i / d) (hρ.axis s.1 s.2) (hρ.degree s.1)

/-- **New numbers do not change the tangent lines at a marked point.** -/
theorem pullback_eulerClass_markBundle [DecidableEq V] [DecidableEq V'] [Fintype E] [Fintype E']
    (k : Fin n) : hρ.pullback ((Γ'.markBundle (Γ'.speed u) k).eulerClass Γ'.two_lt_numPoints) =
      (Γ.markBundle (Γ.speed u) k).eulerClass Γ.two_lt_numPoints :=
  hρ.toIsRenumbering.pullback_eulerClass_markBundle hρ.endWeight_speed k

end IsRenumbering

end GromovWitten.ToricTriangulation.MapGraph
