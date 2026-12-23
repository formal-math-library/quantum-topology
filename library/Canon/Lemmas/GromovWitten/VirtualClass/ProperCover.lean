/-
Finitely many proper maps with disjoint images.
-/
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper maps with disjoint images

Finitely many proper maps have closed images.  If different images are disjoint and they cover the
space, they are open too, and each image has the quotient topology.

## Main results

* `GromovWitten.isOpenEmbedding_of_isCompact_preimage`.
-/

open Function Set Topology

namespace GromovWitten

/-- **Charts from proper maps.**  Let the images of finitely many continuous maps be equal or
disjoint and cover an open set `U` of a locally compact Hausdorff space, and let the preimages of
compact sets in `U` be compact.  Then the quotient of a source by the fibres of its map is open in
the space. -/
theorem isOpenEmbedding_of_isCompact_preimage {ι M : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {U : Set M} (hU : IsOpen U) {G : ∀ i, X i → M} (hG : ∀ i, Continuous (G i))
    (hc : ∀ i, ∀ K ⊆ U, IsCompact K → IsCompact (G i ⁻¹' K)) (hcov : ⋃ i, range (G i) = U)
    (hdis : (range fun i => range (G i)).PairwiseDisjoint id) {i : ι} {Q : Type*}
    [TopologicalSpace Q] {π : X i → Q} (hπ : IsQuotientMap π) {e : Q → M} (he : Injective e)
    (heG : e ∘ π = G i) : IsOpenEmbedding e := by
  have hmem (j x) : G j x ∈ U := hcov ▸ mem_iUnion.2 ⟨j, x, rfl⟩
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  set F : ∀ j, X j → U := fun j => codRestrict (G j) U (hmem j)
  have hF (j) : IsClosedMap (F j) := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨(hG j).codRestrict _, fun K hK => ?_⟩).isClosedMap
    have h := hc j (Subtype.val '' K) (by simp) (hK.image continuous_subtype_val)
    rwa [show G j = Subtype.val ∘ F j from rfl, preimage_comp,
      preimage_image_eq _ Subtype.val_injective] at h
  have hFo : IsOpen (range (F i)) := by
    have h : (range (F i))ᶜ = ⋃ j : {j // range (G j) ≠ range (G i)}, range (F j) := by
      ext ⟨m, hm⟩
      obtain ⟨k, x, rfl⟩ := mem_iUnion.1 (hcov ▸ hm)
      simp only [mem_compl_iff, mem_range, mem_iUnion, Subtype.exists, F, Subtype.ext_iff,
        val_codRestrict_apply]
      refine ⟨fun h => ⟨k, fun hk => h ?_, x, rfl⟩, fun ⟨j, hj, y, hy⟩ ⟨z, hz⟩ =>
        disjoint_left.1 (hdis ⟨j, rfl⟩ ⟨i, rfl⟩ hj) ⟨y, rfl⟩ ⟨z, hz.trans hy.symm⟩⟩
      exact hk.subset (mem_range_self x)
    rw [← isClosed_compl_iff, h]
    exact isClosed_iUnion_of_finite fun j => (hF j).isClosed_range
  have heU (q) : e q ∈ U := by
    obtain ⟨x, rfl⟩ := hπ.surjective q
    exact Set.mem_of_eq_of_mem (congrFun heG x) (hmem i x)
  have heF : codRestrict e U heU ∘ π = F i := funext fun x => Subtype.ext (congrFun heG x)
  have hemb : IsClosedEmbedding (codRestrict e U heU) := by
    refine .of_continuous_injective_isClosedMap (hπ.continuous_iff.2 (heF ▸ (hG i).codRestrict _))
      (fun q q' h => he (congrArg Subtype.val h)) fun S hS => ?_
    rw [← image_preimage_eq S hπ.surjective, ← image_comp, heF]
    exact hF i _ (hS.preimage hπ.continuous)
  refine hU.isOpenEmbedding_subtypeVal.comp ⟨hemb.isEmbedding, ?_⟩
  rwa [← hπ.surjective.range_comp, heF]

end GromovWitten
