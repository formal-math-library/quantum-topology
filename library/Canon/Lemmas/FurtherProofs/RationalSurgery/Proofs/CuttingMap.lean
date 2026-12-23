/-
The sides of a Heegaard splitting are cut into a ball along spanning discs.
-/
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold

/-!
# Cutting maps of the sides of a splitting

Discs in a side of a Heegaard splitting, whose thickenings cut it into balls and whose boundary
curves leave the surface connected, present the side as a ball with discs of its boundary
identified in pairs.

## Main results

* `FurtherProofs.RationalSurgery.nonempty_cuttingMap_left` and `nonempty_cuttingMap_right`.
-/

noncomputable section

open Canon Set

namespace FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ} {A B S : Set M}
  {γ : Fin k → Set M}

private theorem nonempty_cuttingMap_of_isHandlebody (hA : IsHandlebody g A)
    (hS : Subtype.val '' manifoldBoundary 3 A = S)
    (hγ : Floer.Heegaard.BoundsDiscSystem A S γ) (hc : IsPreconnected (S \ ⋃ i, γ i)) :
    Nonempty (CuttingMap A S γ) := by
  obtain ⟨E, hE, hoff, hballs⟩ := hγ
  have h1 := hA.compactSpace
  have h2 := hA.connectedSpace
  have body : SlabsInBody E A S :=
    { isManifold := hA.isTopologicalManifoldWithBoundary
      isCompact := isCompact_iff_compactSpace.2 h1
      boundary_eq := hS
      isEmbedding := fun i => (hE i).1
      range_subset := fun i => (hE i).2.1
      mem_iff := fun i => (hE i).2.2.1
      disjoint := hoff }
  exact body.nonempty_cuttingMap (nonempty_coe_sort.1 h2.toNonempty) hballs hc
    fun i => (hE i).2.2.2

/-- The first side of a splitting has a cutting map. -/
theorem nonempty_cuttingMap_left (h : IsHeegaardSplitting g A B)
    (hγ : Floer.Heegaard.BoundsDiscSystem A (A ∩ B) γ)
    (hc : IsPreconnected ((A ∩ B) \ ⋃ i, γ i)) : Nonempty (CuttingMap A (A ∩ B) γ) :=
  nonempty_cuttingMap_of_isHandlebody h.isHandlebody_left h.inter_eq_boundary_left hγ hc

/-- The second side of a splitting has a cutting map. -/
theorem nonempty_cuttingMap_right (h : IsHeegaardSplitting g A B)
    (hγ : Floer.Heegaard.BoundsDiscSystem B (A ∩ B) γ)
    (hc : IsPreconnected ((A ∩ B) \ ⋃ i, γ i)) : Nonempty (CuttingMap B (A ∩ B) γ) :=
  nonempty_cuttingMap_of_isHandlebody h.isHandlebody_right h.inter_eq_boundary_right hγ hc

end FurtherProofs.RationalSurgery

end
