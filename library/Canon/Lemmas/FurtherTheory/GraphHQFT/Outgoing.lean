/-
G-graphs in manifolds whose whole boundary is outgoing.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# `G`-graphs in manifolds whose whole boundary is outgoing

A 3-manifold with pointed boundary is given as a cobordism, with an incoming and an outgoing part of
the boundary.  The incoming part can be turned into an outgoing one, which changes no `G`-graph.

## Main definitions

* `FurtherTheory.GraphHQFT.outgoing`: the cobordism without incoming boundary.
* `FurtherTheory.GraphHQFT.GGraph.allOutgoing`: the same `G`-graph in this cobordism.
-/

open Set
open scoped Manifold

universe v

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The cobordism on the same manifold whose whole boundary is outgoing. -/
def outgoing (W : HQFT.Cobordism.{0} 2) : HQFT.Cobordism.{0} 2 :=
  (FieldTheoryResults.HQFTUnique.cup (X := PUnit.{1}) (x := PUnit.unit)
    { W with
      charMap := .const _ PUnit.unit
      charMap_basepoint₀ := fun _ _ => rfl
      charMap_basepoint₁ := fun _ _ => rfl }).toCobordism

theorem isEmpty_base₀_outgoing (W : HQFT.Cobordism.{0} 2) : IsEmpty (outgoing W).base₀.M :=
  inferInstanceAs (IsEmpty (HQFT.Model.emptyX PUnit.{1} PUnit.unit 2).M)

theorem boundaryPoints_outgoing (W : HQFT.Cobordism.{0} 2) :
    boundaryPoints (outgoing W) = boundaryPoints W := by
  have := isEmpty_base₀_outgoing W
  ext w
  constructor
  · rintro (⟨m, -, -⟩ | ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩)
    exacts [this.elim m, .inl ⟨m, hm, rfl⟩, .inr ⟨m, hm, rfl⟩]
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [.inr ⟨_, .inl ⟨m, hm, rfl⟩, rfl⟩, .inr ⟨_, .inr ⟨m, hm, rfl⟩, rfl⟩]

/-- The same ribbon graph. -/
def RibbonGraph.outgoing {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) :
    RibbonGraph (outgoing W) where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc := Γ.arc
  coupon := Γ.coupon
  isThick_arc := Γ.isThick_arc
  isThick_coupon := Γ.isThick_coupon
  arc_eq_coupon := Γ.arc_eq_coupon
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint := Γ.arc_disjoint
  arc_coupon := Γ.arc_coupon
  end_notMem r e h := by
    rw [boundaryPoints_outgoing]
    exact Γ.end_notMem r e h

/-- The same `G`-graph in the manifold without incoming boundary. -/
def GGraph.allOutgoing {X : Type v} [TopologicalSpace X] {x : X} (P : GGraph X x) : GGraph X x where
  space := GraphHQFT.outgoing P.space
  graph := P.graph.outgoing
  points := P.points
  point_mem := P.point_mem
  existsUnique_point := P.existsUnique_point
  mapClass := P.mapClass.comap (.id _) fun _ hp =>
    (boundaryPoints_outgoing P.space ▸ hp : _ ∈ boundaryPoints P.space ∪ P.points)

end FurtherTheory.GraphHQFT
