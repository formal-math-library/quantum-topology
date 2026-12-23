import Canon.Lemmas.DGGPR.Proofs.RibbonCurve
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.UnionPairs

/-!
# Marked legs end like ribbons

A ribbon of a decorated cobordism runs into a marked point with the vector of this point pushed along
the collar, not with its opposite (`DGGPR.CobordismGraph.exists_isEndSegment`).  The marked legs are
those that end in the same way.

## Main results

* `FurtherNotions.isMarkedLeg_iff_isEndSegment`: the comparison.
-/

open CategoryTheory DGGPR DefectTQFT FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

universe v u

namespace FurtherNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- A leg is marked exactly when it ends, with its framing, where a ribbon of its colour and
direction can run into the boundary. -/
theorem isMarkedLeg_iff_isEndSegment
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (d : T.DualData C)
    (a : Fin T.card × Fin 4) {G : CobordismGraph (S := S) (S' := S') V}
    {ρ : Fin G.diagram.graph.ribbons} {e : Bool} (hc : G.diagram.colouring.ribbon ρ = d.obj a)
    (hd : (e == G.diagram.graph.dir ρ) = T.outgoing a) :
    IsMarkedLeg d a ↔ ∃ B, G.IsEndSegment ρ e B ∧ T.legFrame a 1 = B 0 := by
  have h0 : G.diagram.graph.upward (ρ, e) false = !T.outgoing a := by
    simp [RibbonGraphB.upward, hd]
  have h1 : G.diagram.graph.upward (ρ, e) true = T.outgoing a := by
    simp [RibbonGraphB.upward, hd]
  constructor
  · rintro (⟨p, hp, hpc, hps, hv⟩ | ⟨p, hp, hpc, hps, hv⟩)
    · exact ⟨_, Or.inl ⟨p, hp, hpc.trans hc.symm, hps.trans h0.symm, rfl⟩, hv⟩
    · exact ⟨_, Or.inr ⟨p, hp, hpc.trans hc.symm, hps.trans h1.symm, rfl⟩, hv⟩
  · rintro ⟨B, ⟨p, hp, hpc, hps, rfl⟩ | ⟨p, hp, hpc, hps, rfl⟩, hv⟩
    · exact Or.inl ⟨p, hp, hpc.trans hc, hps.trans h0, hv⟩
    · exact Or.inr ⟨p, hp, hpc.trans hc, hps.trans h1, hv⟩

end FurtherNotions
