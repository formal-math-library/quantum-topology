/-
Small neighbourhoods with contractible intersections in the levels of a hypercovering.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.Neighbourhoods.Contractible

/-!
# Small neighbourhoods in the levels of a hypercovering

The levels of a truncated semi-simplicial variety are smooth projective varieties, so their points
have small neighbourhoods whose finite intersections are empty or contractible.

## Main results

* `FurtherNotions.WeightFiltration.exists_contractibleNeighbourhoods_level`.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b m : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- **Small neighbourhoods in the levels.**  The points of the levels of an augmented
semi-simplicial variety have neighbourhoods, as small as one likes, such that all finite
intersections of them that are not empty are contractible. -/
theorem exists_contractibleNeighbourhoods_level (X : SmoothTruncation Z m) {M : Type}
    [TopologicalSpace M] (ε : (levelSpace X).Augmentation M) (p : ℕ)
    (U : ε.level (p + 1) → Set (ε.level (p + 1))) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ N : ε.level (p + 1) → Set (ε.level (p + 1)), (∀ x, N x ∈ 𝓝 x ∧ N x ⊆ U x) ∧
      ∀ F : Finset (ε.level (p + 1)), F.Nonempty → (⋂ x ∈ F, N x).Nonempty →
        ContractibleSpace ↥(⋂ x ∈ F, N x) := by
  by_cases h : p < m
  · let e : ε.level (p + 1) ≃ₜ (X.obj ⟨p, h⟩).points := ε.levelHomeo p h
    obtain ⟨N, hN, hc⟩ := exists_contractibleNeighbourhoods (X.obj ⟨p, h⟩)
      (fun x => e.symm ⁻¹' U (e.symm x)) fun x => e.symm.continuous.continuousAt (hU _)
    refine ⟨fun x => e ⁻¹' N (e x), fun x => ⟨e.continuous.continuousAt
      ((hN _).1.mem_nhds (hN _).2.1), fun y hy => by simpa using (hN _).2.2 hy⟩, fun F hF hne => ?_⟩
    have hi : ⋂ x ∈ F, e ⁻¹' N (e x) = e ⁻¹' ⋂ y ∈ F.map e.toEmbedding, N y := by
      ext y
      simp only [mem_iInter, mem_preimage]
      exact (Finset.forall_mem_map (f := e.toEmbedding) (p := fun z _ => e y ∈ N z)).symm
    obtain ⟨y, hy⟩ := hne
    have := hc (F.map e.toEmbedding) hF.map ⟨e y, (Set.ext_iff.1 hi y).1 hy⟩
    exact (e.sets hi).contractibleSpace
  · exact ⟨U, fun x => ⟨hU x, subset_rfl⟩, fun F ⟨x, _⟩ => absurd x.1.down h⟩

end FurtherNotions.WeightFiltration
