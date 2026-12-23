/-
A set stays connected without an arc whose two sides are joined beside it.
-/
import Mathlib.Topology.Connected.Clopen

/-!
# Sets cut along an arc

A connected set stays connected without a closed set if the points near the closed set but off it
lie in one connected part of the rest.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_sdiff_of_sides`
-/

open Set

namespace FurtherProofs.ContactClass

/-- A connected set `U` stays connected without a closed set `C` if a neighbourhood of `C` in `U`
lies off `C` in one connected part of the rest. -/
theorem isPreconnected_sdiff_of_sides {X : Type*} [TopologicalSpace X] {U C O T : Set X}
    (hU : IsPreconnected U) (hC : IsClosed C) (hO : IsOpen O) (hCO : U ∩ C ⊆ O)
    (hT : IsPreconnected T) (hTU : T ⊆ U \ C) (hOT : (U ∩ O) \ C ⊆ T) : IsPreconnected (U \ C) := by
  intro u v hu hv huv hnu hnv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U \ C ⊆ u ∪ v → ((U \ C) ∩ u).Nonempty →
      ((U \ C) ∩ v).Nonempty → (U \ C) ∩ (u ∩ v) = ∅ → ¬ T ⊆ u := by
    rintro u v hu hv huv ⟨x, ⟨hxU, -⟩, hxu⟩ ⟨y, ⟨hyU, hyC⟩, hyv⟩ hne hTu
    obtain ⟨z, hzU, hzu, hzv, hzC⟩ := hU (u ∪ O) (v ∩ Cᶜ) (hu.union hO)
      (hv.inter hC.isOpen_compl) (fun z hz => by
        by_cases hzC : z ∈ C
        · exact Or.inl (Or.inr (hCO ⟨hz, hzC⟩))
        · exact (huv ⟨hz, hzC⟩).imp Or.inl fun h => ⟨h, hzC⟩) ⟨x, hxU, Or.inl hxu⟩
      ⟨y, hyU, hyv, hyC⟩
    refine eq_empty_iff_forall_notMem.1 hne z ⟨⟨hzU, hzC⟩, hzu.elim id fun h => ?_, hzv⟩
    exact hTu (hOT ⟨⟨hzU, h⟩, hzC⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 hT u v hu hv (hTU.trans huv)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hTU).trans hne.le)) with h | h
  · exact key u v hu hv huv hnu hnv hne h
  · exact key v u hv hu (union_comm u v ▸ huv) hnv hnu (inter_comm u v ▸ hne) h

end FurtherProofs.ContactClass
