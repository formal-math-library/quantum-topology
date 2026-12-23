/-
The walls over two-sided sets are the elevations of the sets.
-/
import Canon.Other.Proofs.Lemmas.Topology.LiftedWalls
import Canon.Published2.DualTree.Elevation

/-!
# Walls in a covering

The proofs describe a wall over a family of two-sided subsets of a space by the index of a set and
a component of its preimage in a covering space.  Officially these are the elevations of the sets.

## Main results

* `Published2.Links.DualTree.carrier_mk`: the subset that an elevation consists of.
* `Published2.Links.DualTree.wallEquiv`: the walls are the elevations.
-/

open Set
open Published2.DualTree (Elevation)

namespace Published2.Links.DualTree

variable {ι X E : Type*} [TopologicalSpace E]

/-- The elevation through a point of the covering space is the component of the preimage. -/
theorem carrier_mk {p : E → X} {S : ι → Set X} {i : ι} (x : p ⁻¹' S i) :
    Elevation.carrier (p := p) (S := S) ⟨i, x⟩ = connectedComponentIn (p ⁻¹' S i) x :=
  (congrArg (Subtype.val '' ·) connectedComponents_preimage_singleton).trans
    (connectedComponentIn_eq_image x.2).symm

variable [TopologicalSpace X]

/-- **Walls.**  For every family of two-sided sets and every covering of the space: the walls of the
proofs are the elevations of the sets.  An elevation corresponds to the index of its set together
with the subset of the covering space of which it consists. -/
noncomputable def wallEquiv (F : Canon.TwoSidedFamily ι X E) : Elevation F.proj F.set ≃ F.Wall :=
  .ofBijective (fun w => ⟨(w.1, w.carrier), by
    obtain ⟨i, c⟩ := w
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x, x.2, carrier_mk x⟩⟩) <| by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have h' := Prod.ext_iff.1 (congrArg Subtype.val h)
    obtain rfl : i = j := h'.1
    obtain ⟨z, hz, hzx⟩ := h'.2.subset ⟨x, rfl, rfl⟩
    obtain rfl := Subtype.ext hzx
    exact congrArg (Sigma.mk i) hz
  · rintro ⟨⟨i, D⟩, x, hx, h⟩
    exact ⟨⟨i, (⟨x, hx⟩ : F.proj ⁻¹' F.set i)⟩,
      Subtype.ext (Prod.ext rfl ((carrier_mk _).trans h.symm))⟩

end Published2.Links.DualTree
