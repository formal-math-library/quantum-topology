/-
The marked points at which the ribbons of a graph in a bordism end.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# The ends of the ribbons of a graph in a bordism

At every marked point of the two ends of a bordism a ribbon of a graph ends, which has the colour of
the point.  A ribbon that reaches the bottom or the top of the cube ends at a marked point.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.EndsAt`: a ribbon ends at a marked point.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A ribbon that reaches a face of the cube ends there at a point of the boundary, which has its
colour. -/
theorem exists_mem_pts {A B : Boundary C} (D : Diagram A B) {ρ : Fin D.graph.ribbons} {e top : Bool}
    {x y : ℝ} (h : D.strand ρ (level e) = (x, y, level top)) :
    ∃ a ∈ (if top then B else A).pts, a.1 = (x, y) ∧ D.colouring.ribbon ρ = a.2.2.1 := by
  have hfree : D.graph.IsFree (ρ, e) := by
    by_contra hb
    have h1 := D.strand_mem_openCube ρ (level e) (Diagram.level_mem e) fun e' he' h' => by
      obtain rfl := Diagram.level_inj h'
      exact hb he'
    rw [h] at h1
    cases top <;> exact absurd h1.2 (by norm_num [level])
  obtain ⟨top', a, ha, hc, -, hv, -⟩ := D.free_end _ hfree
  have h2 := h.symm.trans hv
  obtain rfl : top = top' := Diagram.level_inj (congrArg (fun z => z.2.2) h2)
  exact ⟨a, ha, Prod.ext (congrArg (fun z => z.1) h2).symm (congrArg (fun z => z.2.1) h2).symm, hc⟩

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {G : CobordismGraph W}

/-- The ribbon `ρ` of the graph `G` ends on the face `top` of the cube at the marked point `p` of a
surface with collar `c`. -/
def EndsAt (G : CobordismGraph W) (ρ : Fin G.diagram.graph.ribbons)
    {F : BordismB.ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × F.carrier → W.carrier)
    (top : Bool) (p : MarkedPoint C F) : Prop :=
  ∃ a ∈ (if top then G.top else G.bottom).pts, ∃ e,
    G.diagram.strand ρ (level e) = (a.1.1, a.1.2, level top) ∧
      ∃ h, IsProductEnd c G.nhd (G.chart h) top a p

/-- A ribbon has the colour of the marked point at which it ends. -/
theorem EndsAt.colour_eq {F : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool} {p : MarkedPoint C F}
    {ρ : Fin G.diagram.graph.ribbons} (h : EndsAt G ρ c top p) :
    G.diagram.colouring.ribbon ρ = p.colour := by
  obtain ⟨a, ha, e, he, h, hp, -⟩ := h
  obtain ⟨a', ha', h1, h2⟩ := exists_mem_pts G.diagram he
  obtain rfl := (if top then G.top else G.bottom).position_injective a' ha' a ha h1
  exact h2.trans hp

/-- A ribbon ends at every marked point of the incoming end. -/
theorem exists_endsAt_in (G : CobordismGraph W) {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ ρ, EndsAt G ρ W.inCollar false p := by
  obtain ⟨a, ha, h⟩ := G.marks_bottom p hp
  obtain ⟨b, -, hb⟩ := G.diagram.boundary_covered false a ha
  exact ⟨b.1, a, ha, b.2, hb, h⟩

/-- A ribbon ends at every marked point of the outgoing end. -/
theorem exists_endsAt_out (G : CobordismGraph W) {p : MarkedPoint C S'.surface}
    (hp : p ∈ S'.marks) : ∃ ρ, EndsAt G ρ W.outCollar true p := by
  obtain ⟨a, ha, h⟩ := G.marks_top p hp
  obtain ⟨b, -, hb⟩ := G.diagram.boundary_covered true a ha
  exact ⟨b.1, a, ha, b.2, hb, h⟩

/-- A ribbon that reaches the bottom of the cube ends at a marked point of the incoming end. -/
theorem exists_mem_marks_in {ρ : Fin G.diagram.graph.ribbons} {e : Bool} {x y : ℝ}
    (h : G.diagram.strand ρ (level e) = (x, y, level false)) :
    ∃ p ∈ S.marks, EndsAt G ρ W.inCollar false p := by
  obtain ⟨a, ha, h1, -⟩ := exists_mem_pts G.diagram h
  obtain ⟨p, hp, h2⟩ := G.bottom_end a ha
  exact ⟨p, hp, a, ha, e, h.trans (by rw [h1]), h2⟩

/-- A ribbon that reaches the top of the cube ends at a marked point of the outgoing end. -/
theorem exists_mem_marks_out {ρ : Fin G.diagram.graph.ribbons} {e : Bool} {x y : ℝ}
    (h : G.diagram.strand ρ (level e) = (x, y, level true)) :
    ∃ p ∈ S'.marks, EndsAt G ρ W.outCollar true p := by
  obtain ⟨a, ha, h1, -⟩ := exists_mem_pts G.diagram h
  obtain ⟨p, hp, h2⟩ := G.top_end a ha
  exact ⟨p, hp, a, ha, e, h.trans (by rw [h1]), h2⟩

end FurtherTheorems.GeneralisedOrbifolds

end
