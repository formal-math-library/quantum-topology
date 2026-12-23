import Canon.Lemmas.Topology.LocalHomeomorphCountable

/-!
# Local homeomorphisms near a compact set

## Main result

* `Published2.GraphThickening.exists_openPartialHomeomorph`: a local homeomorphism that is injective
  on a compact set is a homeomorphism of a neighbourhood of this set onto an open set.
-/

open Set Topology

namespace Published2.GraphThickening

/-- A map that is a local homeomorphism at the points of a compact set and injective on this set is
a homeomorphism of an open neighbourhood of the set onto an open set. -/
theorem exists_openPartialHomeomorph {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {K : Set X} (hf : IsLocalHomeomorphOn f K)
    (hK : IsCompact K) (hinj : InjOn f K) :
    ∃ φ : OpenPartialHomeomorph X Y, K ⊆ φ.source ∧ ⇑φ = f := by
  obtain ⟨t, ht, hKt, htinj⟩ := hinj.exists_isOpen_superset hK (fun x hx => hf.continuousAt hx)
    fun x hx => by
      obtain ⟨e, he, rfl⟩ := hf x hx
      exact ⟨_, e.open_source.mem_nhds he, e.injOn⟩
  choose e he hef using hf
  set U := t ∩ ⋃ (x) (hx), (e x hx).source
  have hU : IsOpen U :=
    ht.inter (isOpen_iUnion fun x => isOpen_iUnion fun hx => (e x hx).open_source)
  have hfU : IsLocalHomeomorphOn f U := fun y hy => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy.2
    exact ⟨e x hx, hy, hef x hx⟩
  refine ⟨.ofContinuousOpenRestrict (htinj.mono inter_subset_left).toPartialEquiv
    hfU.continuousOn (fun V hV => ?_) hU,
    fun x hx => ⟨hKt hx, mem_iUnion₂.2 ⟨x, hx, he x hx⟩⟩, rfl⟩
  have h := hfU.isOpen_image (Subtype.coe_image_subset U V) (hU.isOpenMap_subtype_val V hV)
  exact (image_comp f Subtype.val V).symm ▸ h

end Published2.GraphThickening
