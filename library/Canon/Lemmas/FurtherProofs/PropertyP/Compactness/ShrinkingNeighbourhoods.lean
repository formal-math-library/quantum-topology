/-
Neighbourhoods of a finite set that shrink to it.
-/
import Mathlib.Topology.Separation.Regular

/-!
# Neighbourhoods of a finite set that shrink to it
-/

open scoped Topology
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Neighbourhoods of a finite set which shrink to it. -/
theorem exists_seq_nhdsSet {X : Type*} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    [FirstCountableTopology X] {S : Set X} (hS : S.Finite) : ∃ W : ℕ → Set X,
      (∀ m, W m ∈ 𝓝ˢ S) ∧ (∀ V ∈ 𝓝ˢ S, ∀ᶠ m in atTop, W m ⊆ V) ∧
        ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ m in atTop, Disjoint V (W m) := by
  choose U hU using fun x : X => (𝓝 x).exists_antitone_basis
  have h1 : ∀ V ∈ 𝓝ˢ S, ∀ᶠ m in atTop, ⋃ x ∈ S, U x m ⊆ V := fun V hV => by
    filter_upwards [(eventually_all_finite hS).2 fun x hx =>
      (hU x).eventually_subset (mem_nhdsSet_iff_forall.1 hV x hx)] with m hm
    exact iUnion₂_subset hm
  refine ⟨fun m => ⋃ x ∈ S, U x m, fun m => mem_nhdsSet_iff_forall.2 fun x hx =>
    mem_of_superset ((hU x).mem m) (subset_biUnion_of_mem (u := fun x => U x m) hx), h1,
    fun x hx => ?_⟩
  obtain ⟨V, hV, V', hV', hVV⟩ := Filter.disjoint_iff.1
    (disjoint_nhds_nhdsSet.2 fun h => hx (hS.isClosed.closure_eq ▸ h))
  exact ⟨V, hV, (h1 V' hV').mono fun m hm => hVV.mono_right hm⟩

end FurtherProofs.PropertyP
