/-
Components of a union, and connected complements.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular

/-!
# Components and complements

## Main results

* `Published2.DiscSlabs.isPreconnected_compl_iUnion_sdiff`: a connected space stays connected if
  disjoint sets are taken out of it up to their connected edges.
* `Published2.DiscSlabs.connectedComponentIn_union`: a connected set joins the components that it
  meets.
-/

open Set Topology Function

namespace Published2.DiscSlabs

/-- If disjoint closed sets `D p` are taken out of a connected space, but their connected edges
`C p` are left, then the rest is connected. -/
theorem isPreconnected_compl_iUnion_sdiff {S α : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    [Finite α] {D C : α → Set S} (hD : ∀ p, IsClosed (D p)) (hd : Pairwise (Disjoint on D))
    (hC : ∀ p, C p ⊆ D p) (hc : ∀ p, IsPreconnected (C p)) (ho : ∀ p, IsOpen (D p \ C p)) :
    IsPreconnected (⋃ p, D p \ C p)ᶜ := by
  have hP : IsClosed (⋃ p, D p \ C p)ᶜ := (isOpen_iUnion ho).isClosed_compl
  have hCP (p : α) : C p ⊆ (⋃ p, D p \ C p)ᶜ := fun x hx h => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    obtain rfl | hpq := eq_or_ne p q
    · exact hq.2 hx
    · exact disjoint_left.1 (hd hpq) (hC p hx) hq.1
  have hDP {p : α} {x : S} (hx : x ∈ D p) (h : x ∈ (⋃ p, D p \ C p)ᶜ) : x ∈ C p := by
    by_contra hn
    exact h (mem_iUnion.2 ⟨p, hx, hn⟩)
  refine isPreconnected_iff_subset_of_disjoint_closed.2 fun u v hu hv huv hd' => ?_
  set P := (⋃ p, D p \ C p)ᶜ with hPdef
  have hCuv (p : α) (h : ¬ C p ⊆ u) : C p ⊆ v :=
    ((isPreconnected_iff_subset_of_disjoint_closed.1 (hc p) u v hu hv ((hCP p).trans huv)
      (subset_empty_iff.1 ((inter_subset_inter_left _ (hCP p)).trans hd'.subset))).resolve_left h)
  let A := P ∩ u ∪ ⋃ p : {p // C p ⊆ u}, D p
  let B := P ∩ v ∪ ⋃ p : {p // ¬ C p ⊆ u}, D p
  have hA : IsClosed A := (hP.inter hu).union (isClosed_iUnion_of_finite fun p => hD p)
  have hB : IsClosed B := (hP.inter hv).union (isClosed_iUnion_of_finite fun p => hD p)
  have hAB : univ ⊆ A ∪ B := fun x _ => by
    by_cases hx : x ∈ P
    · exact (huv hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inl ⟨hx, h⟩
    · obtain ⟨p, hp, -⟩ := mem_iUnion.1 (not_not.1 hx)
      by_cases h : C p ⊆ u
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨p, h⟩, hp⟩))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨p, h⟩, hp⟩))
  have hdAB : univ ∩ (A ∩ B) = ∅ := by
    rw [univ_inter, eq_empty_iff_forall_notMem]
    have key {x : S} (hx : x ∈ P) (hxu : x ∈ u) (hxv : x ∈ v) : False :=
      eq_empty_iff_forall_notMem.1 hd' x ⟨hx, hxu, hxv⟩
    rintro x ⟨⟨hx, hxu⟩ | hx, ⟨hx', hxv⟩ | hx'⟩
    · exact key hx hxu hxv
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hx'
      exact key hx hxu (hCuv p p.2 (hDP hp hx))
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      exact key hx' (p.2 (hDP hp hx')) hxv
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq⟩ := mem_iUnion.1 hx'
      obtain h | h := eq_or_ne (p : α) q
      · exact q.2 (h ▸ p.2)
      · exact disjoint_left.1 (hd h) hp hq
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ A B hA hB hAB
    hdAB).imp (fun h x hx => ?_) fun h x hx => ?_
  · rcases h (mem_univ x) with h | h
    · exact h.2
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact p.2 (hDP hp hx)
  · rcases h (mem_univ x) with h | h
    · exact h.2
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact hCuv p p.2 (hDP hp hx)

/-- In a compact space a point and a closed set that misses its component are separated by a set
that is open and closed. -/
theorem exists_isClopen_of_disjoint_connectedComponent {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {y : Y} {K : Set Y} (hK : IsClosed K) (h : Disjoint (connectedComponent y) K) :
    ∃ V, IsClopen V ∧ y ∈ V ∧ Disjoint V K := by
  have hU : ∀ x ∈ ⋂ s : {s : Set Y // IsClopen s ∧ y ∈ s}, (s : Set Y), Kᶜ ∈ 𝓝 x := fun x hx =>
    hK.isOpen_compl.mem_nhds (disjoint_left.1 h (by rwa [connectedComponent_eq_iInter_isClopen]))
  have : Nonempty {s : Set Y // IsClopen s ∧ y ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ y⟩⟩
  obtain ⟨V, hV⟩ := exists_subset_nhds_of_isCompact (fun s t => ⟨⟨s ∩ t, s.2.1.inter t.2.1,
    s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩) (fun s => s.2.1.isClosed.isCompact) hU
  exact ⟨V, V.2.1, V.2.2, disjoint_left.2 fun x hx => hV hx⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Joining components.** Let `K` be a closed connected set that contains every component of the
compact set `Q` that it meets. Then `K` is a component of `Q ∪ K`. -/
theorem connectedComponentIn_union {Q K : Set X} (hQ : IsCompact Q) (hK : IsPreconnected K)
    (hKc : IsClosed K) (hQK : ∀ x ∈ Q ∩ K, connectedComponentIn Q x ⊆ K) {x : X} (hx : x ∈ K) :
    connectedComponentIn (Q ∪ K) x = K := by
  refine Subset.antisymm (fun y hy => ?_) (hK.subset_connectedComponentIn hx subset_union_right)
  by_contra hyK
  have hyQ : y ∈ Q := (connectedComponentIn_subset _ _ hy).resolve_right hyK
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  obtain ⟨V, hV, hyV, hVK⟩ := exists_isClopen_of_disjoint_connectedComponent
    (y := (⟨y, hyQ⟩ : Q)) (K := Subtype.val ⁻¹' K) (hKc.preimage continuous_subtype_val) <| by
      refine disjoint_left.2 fun z hz hzK => hyK (hQK z ⟨z.2, hzK⟩ ?_)
      rw [← connectedComponentIn_eq (x := y)]
      · exact mem_connectedComponentIn hyQ
      · rw [connectedComponentIn_eq_image hyQ]
        exact mem_image_of_mem _ hz
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV.isOpen
  have hO' : (Q ∪ K) ∩ (O \ K) = Q ∩ O := by
    ext z
    constructor
    · rintro ⟨hz, hzO, hzK⟩
      exact ⟨hz.resolve_right hzK, hzO⟩
    · rintro ⟨hzQ, hzO⟩
      exact ⟨Or.inl hzQ, hzO, disjoint_left.1 hVK (show (⟨z, hzQ⟩ : Q) ∈ _ from hzO)⟩
  have hcl : IsClosed (Q ∩ O) := by
    have := hQ.isClosed.isClosedMap_subtype_val _ hV.isClosed
    rwa [Subtype.image_preimage_coe] at this
  have hC : IsPreconnected (connectedComponentIn (Q ∪ K) x) := isPreconnected_connectedComponentIn
  obtain ⟨z, hz, hz1, hz2⟩ := hC (O \ K) (Q ∩ O)ᶜ (hO.sdiff hKc) hcl.isOpen_compl
    (fun z hz => (em (z ∈ Q ∩ O)).imp (fun h => (hO' ▸ h : z ∈ (Q ∪ K) ∩ (O \ K)).2) id)
    ⟨y, hy, hyV, hyK⟩ ⟨x, mem_connectedComponentIn (Or.inr hx), fun h =>
      disjoint_left.1 hVK (show (⟨x, h.1⟩ : Q) ∈ _ from h.2) hx⟩
  exact hz2 (hO' ▸ ⟨connectedComponentIn_subset _ _ hz, hz1⟩)

end Published2.DiscSlabs
