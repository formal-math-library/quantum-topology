/-
Uniformizing groups of isometries and the official complete hyperbolic structures.
-/
import Canon.Bridge.Proofs.Hyperbolic.Structures

/-!
# Uniformizing groups and complete hyperbolic structures

In the proofs a group of isometries of hyperbolic 3-space uniformizes a space when it acts freely
and properly discontinuously and the space is homeomorphic to the orbit space; a space is a
hyperbolic 3-manifold when such a group exists. The official notion is a complete hyperbolic
structure, which consists of the group and the homeomorphism.

## Main results

* `Published2.Links.Uniformizing.isUniformizingGroup_iff`: the uniformizing groups of a space are
  the groups of its complete hyperbolic structures.
* `Published2.Links.Uniformizing.isHyperbolicThreeManifold_iff`: the hyperbolic 3-manifolds of the
  proofs are the spaces with a complete hyperbolic structure.
-/

noncomputable section

namespace Published2.Links.Uniformizing

open Hyperbolic (CompleteStructure isometryGroupEquiv otherGroup)

variable {X : Type*} [TopologicalSpace X]

/-- **Uniformizing groups are the groups of complete hyperbolic structures**: a group of isometries
of the upper half-space uniformizes a space in the sense of the proofs exactly when the space has an
official complete hyperbolic structure with the corresponding group. -/
theorem isUniformizingGroup_iff
    (Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) :
    Canon.IsUniformizingGroup (otherGroup Γ) X ↔ ∃ S : CompleteStructure X, S.Γ = Γ :=
  ⟨fun h => (CompleteStructure.exists_otherGroup_eq h).imp fun _ =>
    fun h => Subgroup.map_injective isometryGroupEquiv.injective h,
    fun ⟨S, h⟩ => h ▸ S.isUniformizingGroup⟩

/-- **Hyperbolic 3-manifolds are the spaces with a complete hyperbolic structure**: the notion of
the proofs, by uniformizing groups, and the official one agree for every space. -/
theorem isHyperbolicThreeManifold_iff :
    Canon.IsHyperbolicThreeManifold X ↔ Nonempty (CompleteStructure X) :=
  Hyperbolic.isHyperbolicThreeManifold_iff

end Published2.Links.Uniformizing

end
