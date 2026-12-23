/-
The fundamental group acts on the ordered leaves of the universal cover.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSpace
import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.Hom.Basic

/-!
# The action on the ordered leaf space

The deck transformations of the universal cover of a co-oriented foliation keep the order of the
leaves.

## Main results

* `LeafSpace.IsBelow.smul`: the translates of an upward path are upward.
* `LeafSpace.exists_hom_orderIso`: the action by automorphisms of the order.
-/

open Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold.LeafSpace

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y} {x : Y}
  {S : Set (HeightChart Y)} {l m : LeafSpace F x}

/-- The deck transformations keep the order of the leaves. -/
theorem IsBelow.smul (h : IsBelow S l m) (g : FundamentalGroup Y x) :
    IsBelow S (g • l) (g • m) := by
  obtain ⟨y, z, q, t, ht, rfl, rfl⟩ := h
  refine ⟨y, z, g.toPath.symm.trans q, t, ht, rfl, ?_⟩
  exact congrArg (mk F) (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- The fundamental group acts by automorphisms of the order of the leaves. -/
theorem exists_hom_orderIso [PartialOrder (LeafSpace F x)]
    (h : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) :
    ∃ ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x), ∀ g l, ρ g l = g • l := by
  have hlt (g : FundamentalGroup Y x) {l m : LeafSpace F x} (hlm : l < m) : g • l < g • m :=
    (h _ _).2 (((h _ _).1 hlm).smul g)
  have hle (g : FundamentalGroup Y x) {l m : LeafSpace F x} (hlm : l ≤ m) : g • l ≤ g • m :=
    hlm.eq_or_lt.elim (fun e => (congrArg (g • ·) e).le) fun hlm => (hlt g hlm).le
  refine ⟨.mk' (fun g => ⟨MulAction.toPerm g, fun {l m} => ⟨fun hlm => ?_, hle g⟩⟩) fun g g' => ?_,
    fun g l => rfl⟩
  · simpa using hle g⁻¹ hlm
  · exact RelIso.ext fun l => mul_smul g g' l

end FurtherProofs.GraphManifold.LeafSpace
