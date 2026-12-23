/-
What cuts a loop at a node of a clasper.
-/
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel

/-!
# Cutting a loop

An edge may join a node to itself.  In the model of the node, seen from one end of the edge, such a
loop is cut by a shorter node, a leaf joined to it, and a second leaf which is linked with the first
one and takes over the band of the loop: the surgery along the two solid tori of the first leaf
gives the model back and carries the solid torus of the second leaf to the one of the old node.

## Main definitions

* `FurtherNotions.NullClaspers.IsLoopCut`
-/

open Set Clasper Clasper.TreeSurgery

noncomputable section

namespace FurtherNotions.NullClaspers

/-- The short node `s`, the leaf `l` joined to it at slot `0` and the leaf `r` at the far end of the
loop cut the loop at slot `0` of the standard node: the map `f` and the solid tori `ν` realise,
within `S`, the surgery along the solid tori at slot `0` of the short node and of the leaf `l`, and
`f` carries the solid torus of the leaf `r` to the one at slot `0` of the standard node. -/
structure IsLoopCut (s l r f : ℝ × ℂ → ℝ × ℂ) (ν : Bool → ℝ × ℂ → ℝ × ℂ) (S : Set (ℝ × ℂ)) :
    Prop where
  /-- The short node lies in the standard one, off the band at slot `0`. -/
  node : ∀ p ∈ nodeDomain, SmoothPosAt s p ∧ s p ∈ nodeDomain \ stdOverlap
  /-- The short node is embedded. -/
  node_inj : InjOn s nodeDomain
  /-- At the other slots the short node is the standard one. -/
  node_eq : ∀ k ≠ 0, ∀ q ∈ stdOverlap ∪ tubeRegion, s (slotRot k q) = slotRot k q
  /-- The first leaf lies in the standard node near slot `0`, off the band. -/
  left : ∀ q ∈ leafDomain, SmoothPosAt l q ∧ l q ∈ nodeDomain \ stdOverlap ∧ 3 / 2 < (l q).2.re
  /-- The first leaf is embedded. -/
  left_inj : InjOn l leafDomain
  /-- The second leaf lies in the standard node near slot `0`. -/
  right : ∀ q ∈ leafDomain, SmoothPosAt r q ∧ r q ∈ nodeDomain ∧ 3 / 2 < (r q).2.re
  /-- The second leaf is embedded. -/
  right_inj : InjOn r leafDomain
  /-- The second leaf takes over the band. -/
  right_eq : ∀ q ∈ stdOverlap, r q = q
  /-- The first leaf is joined to the short node by a band. -/
  node_left : ∀ p ∈ nodeDomain, ∀ q ∈ leafDomain, s p = l q ↔ q ∈ stdOverlap ∧ p = stdFlip false q
  /-- The second leaf is disjoint from the short node. -/
  node_right : ∀ p ∈ nodeDomain, ∀ q ∈ leafDomain, s p ≠ r q
  /-- The two leaves are disjoint. -/
  left_right : ∀ p ∈ leafDomain, ∀ q ∈ leafDomain, l p ≠ r q
  /-- The surgery along the two solid tori of the first leaf. -/
  exchange : IsSupportedExchange stdOr (fun b => bif b then l ∘ stdTube else s ∘ stdTube) ν f S
  /-- The surgery takes place in the standard node, off the bands. -/
  subset : S ⊆ nodeDomain \ ⋃ k, slotRot k '' stdOverlap
  /-- The surgery avoids the solid tori at the other slots. -/
  notMem : ∀ k ≠ 0, ∀ q ∈ tubeRegion, slotRot k q ∉ S
  /-- The solid torus of the second leaf is carried to the one of the standard node. -/
  map_tube : ∀ t (w : ℂ), ‖w‖ ≤ 1 → f (r (stdTube (t, w))) = stdTube (t, w)

end FurtherNotions.NullClaspers

end
