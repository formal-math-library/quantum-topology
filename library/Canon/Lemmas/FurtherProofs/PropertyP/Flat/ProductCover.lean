/-
Products which cover an invariant part of a space with a group.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Coverings by products

A group acts on two spaces and on a third one, an invariant part of which is the quotient of the
product of the two by the elements `(g, g⁻¹)`.

## Main definition

* `FurtherProofs.PropertyP.IsProductCover G F O`: the product covers the set `O`.
-/

open Set

namespace FurtherProofs.PropertyP

variable (G : Type*) {M S P : Type*} [Group G] [TopologicalSpace M] [TopologicalSpace S]
  [TopologicalSpace P] [MulAction G M] [MulAction G S] [MulAction G P] {F : S × P → M} {O : Set M}

/-- The product of two spaces on which the group acts covers the set `O`. -/
structure IsProductCover (F : S × P → M) (O : Set M) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph F
  range_eq : range F = O
  map_smul (g h : G) (x : S × P) : F (g • x.1, h • x.2) = (g * h) • F x
  exists_eq (x y : S × P) : F x = F y → ∃ g : G, y = (g • x.1, g⁻¹ • x.2)

variable {G}

/-- The set is open. -/
theorem IsProductCover.isOpen (hF : IsProductCover G F O) : IsOpen O :=
  hF.range_eq ▸ hF.isLocalHomeomorph.isOpenMap.isOpen_range

end FurtherProofs.PropertyP
