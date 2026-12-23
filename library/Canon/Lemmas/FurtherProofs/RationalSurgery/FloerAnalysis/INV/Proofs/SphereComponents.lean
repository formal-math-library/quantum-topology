/-
Closed surfaces of large Euler characteristic consist of spheres.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Bridge.Proofs.Sutured.SphereCurve

/-!
# Components of Euler characteristic two

The Euler characteristics of the components of a closed oriented surface add up and none is more
than two.  If their sum is twice their number, each is two and each component has genus zero.

## Main results

* `FloerAnalysis.INV.exists_hasEulerChar_preimage`: finitely many components together.
* `FloerAnalysis.INV.isSurfaceOfType_zero_connectedComponent`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open Canon

variable (W : ClosedOrientedManifold 2)

/-- Finitely many components together have Euler characteristic at most twice their number. -/
theorem exists_hasEulerChar_preimage (s : Finset (ConnectedComponents W.carrier)) :
    ∃ a : ℤ, HasEulerChar ↥(ConnectedComponents.mk ⁻¹' (↑s : Set _) : Set W.carrier) a ∧
      a ≤ 2 * s.card := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) W.carrier
  have : DiscreteTopology (ConnectedComponents W.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(ConnectedComponents.mk ⁻¹'
        (↑(∅ : Finset (ConnectedComponents W.carrier)) : Set (ConnectedComponents W.carrier))) :=
      (isEmpty_subtype _).2 fun x hx => by simp at hx
    exact ⟨0, hasEulerChar_of_isEmpty, by simp⟩
  | @insert q t hq ih =>
    obtain ⟨a, ha, hle⟩ := ih
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    let U : TopologicalSpace.Opens W.carrier :=
      ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    let Y : ClosedOrientedManifold 2 := { carrier := U, orientation := W.orientation.restrict U }
    have : ConnectedSpace Y.carrier := Subtype.connectedSpace isConnected_connectedComponent
    obtain ⟨c, hc, hc2⟩ := Y.exists_hasEulerChar_le_two
    have hfib : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x :=
      connectedComponents_preimage_singleton
    refine ⟨c + a, ?_, by rw [Finset.card_insert_of_notMem hq]; push_cast; omega⟩
    rw [Finset.coe_insert, insert_eq, preimage_union, hfib]
    refine HasEulerChar.union isOpen_connectedComponent
      ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe) ?_
      (show HasEulerChar ↥(connectedComponent x) c from hc) ha
    rw [← hfib]
    exact (disjoint_singleton_left.2 (by simpa using hq)).preimage _

/-- When the Euler characteristic of a closed oriented surface is at least twice its number of
components, every component has genus zero. -/
theorem isSurfaceOfType_zero_connectedComponent {χ : ℤ} (hχ : HasEulerChar W.carrier χ)
    (hle : 2 * (Nat.card (ConnectedComponents W.carrier) : ℤ) ≤ χ) (x : W.carrier) :
    IsSurfaceOfType 0 0 ↥(connectedComponent x) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) W.carrier
  have : DiscreteTopology (ConnectedComponents W.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := Fintype.ofFinite (ConnectedComponents W.carrier)
  obtain ⟨a, ha, hale⟩ := exists_hasEulerChar_preimage W
    (Finset.univ.erase (ConnectedComponents.mk x))
  let U : TopologicalSpace.Opens W.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let Y : ClosedOrientedManifold 2 := { carrier := U, orientation := W.orientation.restrict U }
  have : ConnectedSpace Y.carrier := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨c, hc, hc2⟩ := Y.exists_hasEulerChar_le_two
  have hfib : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x :=
    connectedComponents_preimage_singleton
  have hdis : Disjoint (connectedComponent x) (ConnectedComponents.mk ⁻¹'
      (↑(Finset.univ.erase (ConnectedComponents.mk x)) : Set (ConnectedComponents W.carrier))) := by
    rw [← hfib]
    exact (disjoint_singleton_left.2 (by simp)).preimage _
  have hall := HasEulerChar.union isOpen_connectedComponent
    ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe) hdis
    (show HasEulerChar ↥(connectedComponent x) c from hc) ha
  rw [← hfib, ← preimage_union, Finset.coe_erase, Finset.coe_univ, union_sdiff_self, union_univ,
    preimage_univ] at hall
  have hsum := hχ.unique (hall.of_homeomorph (Homeomorph.Set.univ W.carrier))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    at hale
  have hpos : 0 < Nat.card (ConnectedComponents W.carrier) :=
    Nat.card_pos_iff.2 ⟨⟨ConnectedComponents.mk x⟩, inferInstance⟩
  obtain rfl : c = 2 := by omega
  obtain ⟨n, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface Y
  obtain rfl : n = 0 := by
    have := hc.unique
      ((StandardSurface.hasEulerChar_surface n).of_homeomorph D.toHomeomorph.symm)
    omega
  exact (StandardSurface.isSurfaceOfType 0).of_homeomorph D.toHomeomorph.symm

end FurtherProofs.RationalSurgery.FloerAnalysis.INV
