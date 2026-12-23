/-
The cusp tori of an ideal triangulation are the components of the boundary.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# The components of the boundary of an ideal triangulation

## Main result

* `SpineCalculus.Peripheral.exists_cuspTorus_eq_iff`: the cusp tori are the components of the
  boundary.
-/

open Set TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

namespace SpineCalculus.Peripheral

/-- **The cusp tori are the components of the boundary** of a manifold with an ideal triangulation:
a set is the torus of a cusp if and only if it is a connected component of the boundary. -/
theorem exists_cuspTorus_eq_iff {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
    {S : Set M} :
    (∃ h, T.cuspTorus h = S) ↔
      ∃ x ∈ (𝓡∂ 3).boundary M, connectedComponentIn ((𝓡∂ 3).boundary M) x = S := by
  have hb : ⋃ h, T.cuspTorus h = (𝓡∂ 3).boundary M :=
    (iUnion_cuspTorus hI).trans (truncationSurface_eq_boundary T)
  have hsub (h : T.Cusp) : T.cuspTorus h ⊆ (𝓡∂ 3).boundary M := hb ▸ subset_iUnion _ h
  have key {h : T.Cusp} {x : M} (hx : x ∈ T.cuspTorus h) :
      connectedComponentIn ((𝓡∂ 3).boundary M) x = T.cuspTorus h := by
    refine subset_antisymm ?_
      ((isPathConnected_cuspTorus hI h).isConnected.isPreconnected.subset_connectedComponentIn hx
        (hsub h))
    let B : Set M := ⋃ k : {k // k ≠ h}, T.cuspTorus k.1
    have hB : IsClosed B :=
      isClosed_iUnion_of_finite fun k : {k // k ≠ h} => isClosed_cuspTorus hI k.1
    have hd : Disjoint (T.cuspTorus h) B :=
      disjoint_iUnion_right.2 fun k => pairwise_disjoint_cuspTorus hI k.2.symm
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ B
      (isClosed_cuspTorus hI h) hB (fun y hy => ?_) (by rw [hd.inter_eq, inter_empty])).resolve_right
        fun hs => hd.notMem_of_mem_left hx (hs (mem_connectedComponentIn (hsub h hx)))
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hb.symm.subset (connectedComponentIn_subset _ _ hy))
    rcases eq_or_ne k h with rfl | hk'
    exacts [.inl hk, .inr (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩)]
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (isPathConnected_cuspTorus hI h).nonempty
    exact ⟨x, hsub h hx, key hx⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h, hh⟩ := mem_iUnion.1 (hb.symm.subset hx)
    exact ⟨h, (key hh).symm⟩

end SpineCalculus.Peripheral
