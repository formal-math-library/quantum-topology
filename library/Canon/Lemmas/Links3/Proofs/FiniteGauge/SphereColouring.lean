import Canon.Lemmas.Triangulation.SimplexBoundaryColouring
import Canon.Published3.FiniteGauge.SphereColouring

/-!
# Flat colourings of the boundary of the 4-simplex

The functions on the edges of the boundary of the `4`-simplex that are multiplicative on every
triangle are the official flat colourings, and their values at the edges from the vertex `0` are
given by the official bijection `Published3.flatColouringEquiv`.

## Main results

* `Published3.Links.SphereColouring.colouringEquiv`: the functions are the flat colourings.
* `Published3.Links.SphereColouring.flatEquiv_eq`: the two bijections agree.
-/

open TriangulationB

namespace Published3.Links.SphereColouring

variable {X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex (Fin 5)}
  (hK : ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
  (e : K.stdRealization ≃ₜ X) (G : Type*) [Group G]

/-- The multiplicative functions on the edges of the boundary of the `4`-simplex, whatever space it
triangulates, are the flat colourings of the official complex. -/
def colouringEquiv : {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
    ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
      c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) = c (s.edge 0 2 (by decide))} ≃
    (TriangulationB.simplexBoundaryB 3).FlatColouring G where
  toFun c := ⟨fun t => c.1 ⟨t.1, (hK _).2 t.2.1, t.2.2⟩, fun s => c.2 ⟨s.1, (hK _).2 s.2.1, s.2.2⟩⟩
  invFun c := ⟨fun t => c.1 ⟨t.1, (hK _).1 t.2.1, t.2.2⟩, fun s => c.2 ⟨s.1, (hK _).1 s.2.1, s.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The values of a flat colouring** at the edges from the vertex `0` are given by the official
bijection. -/
theorem flatEquiv_eq : simplexBoundaryB.flatEquiv hK e =
    (colouringEquiv hK e G).trans (flatColouringEquiv 1 G) :=
  Equiv.ext fun c => funext fun k => simplexBoundaryB.edgeVal_of_lt hK e c.1 k.succ_pos

end Published3.Links.SphereColouring
