/-
Components of transverse surfaces.
-/
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# Components of transverse surfaces

A closed oriented surface that meets a set transversely in an odd number of points has a connected
component which does so.

## Main result

* `InstantonFloer.IsTransverseSurface.exists_isConnected`
-/

open Set Topology

namespace InstantonFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {K S : Set Y} {F : Finset S}

/-- An open and closed part of a transverse surface is a transverse surface. -/
theorem IsTransverseSurface.subset (h : IsTransverseSurface K S F) {T : Set Y} (hTS : T ⊆ S)
    (hT : IsClopen (Subtype.val ⁻¹' T : Set S)) :
    IsTransverseSurface K T (F.preimage (inclusion hTS) (inclusion_injective hTS).injOn) := by
  obtain ⟨hS, ⟨o⟩, hφ, c, hc, hc0, hK⟩ := h
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hι : IsOpenEmbedding (inclusion hTS) := by
    refine ⟨IsEmbedding.inclusion hTS, ?_⟩
    rw [range_inclusion]
    exact hT.isOpen
  have hi : IsCompact T := by
    have h1 := hT.isClosed.isCompact.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hTS] at h1
  refine ⟨hi, (TopManifold.ROrientation.exists_map_eq _ hι o).nonempty, fun x => ?_,
    c ∘ Prod.map (inclusion hTS) id, hc.comp (hι.prodMap .id), fun x => hc0 _, ?_⟩
  · obtain ⟨φ, hφ, v, hv⟩ := hφ (inclusion hTS x)
    have h1 : range φ ⊆ range (inclusion hTS) := by
      rw [range_inclusion]
      refine (isPreconnected_range hφ.continuous).subset_isClopen hT ⟨_, ⟨v, rfl⟩, ?_⟩
      rw [hv]
      exact x.2
    have h2 (w) : inclusion hTS ⟨φ w, by
        obtain ⟨y, hy⟩ := h1 ⟨w, rfl⟩
        exact hy ▸ y.2⟩ = φ w := rfl
    exact ⟨_, .of_comp _ hι (by exact (funext h2 : inclusion hTS ∘ _ = φ) ▸ hφ), v,
      inclusion_injective hTS ((h2 v).trans hv)⟩
  · ext p
    have := congrArg (fun A => (inclusion hTS p.1, p.2) ∈ A) hK
    simpa [Prod.map] using this

/-- **One component** of a surface with an odd number of intersections has an odd number of
them. -/
theorem IsTransverseSurface.exists_isConnected (h : IsTransverseSurface K S F) (hF : Odd F.card) :
    ∃ T ⊆ S, IsConnected T ∧ ∃ G : Finset T, IsTransverseSurface K T G ∧ Odd G.card := by
  classical
  obtain ⟨hS, -, hφ, -⟩ := id h
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hc (x : S) : IsClopen (connectedComponent x) := by
    refine ⟨isClosed_connectedComponent, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    obtain ⟨φ, hφ, hy'⟩ := hφ y
    refine Filter.mem_of_superset (hφ.isOpen_range.mem_nhds hy') ?_
    rw [connectedComponent_eq hy]
    exact (isPreconnected_range hφ.continuous).subset_connectedComponent hy'
  obtain ⟨q, hq⟩ : ∃ q : ConnectedComponents S,
      Odd (F.filter fun x : S => (x : ConnectedComponents S) = q).card := by
    by_contra! h1
    rw [Finset.card_eq_sum_card_fiberwise (f := ((↑) : S → ConnectedComponents S))
      (t := F.image (↑)) fun x hx => Finset.mem_image_of_mem _ hx] at hF
    exact Nat.not_even_iff_odd.2 hF (Finset.even_sum _ fun q _ => Nat.not_odd_iff_even.1 (h1 q))
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  have hT : (Subtype.val '' connectedComponent x : Set Y) ⊆ S := Subtype.coe_image_subset _ _
  have h1 : (Subtype.val ⁻¹' (Subtype.val '' connectedComponent x) : Set S) =
      connectedComponent x := preimage_image_eq _ Subtype.val_injective
  refine ⟨_, hT, isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, _,
    h.subset hT (by rw [h1]; exact hc x), ?_⟩
  rw [Finset.card_preimage]
  have h2 (y : S) : y ∈ range (inclusion hT) ↔ (y : ConnectedComponents S) = x := by
    rw [range_inclusion, mem_ofPred_eq, ← mem_preimage, h1, ConnectedComponents.coe_eq_coe']
  simpa only [h2] using hq

end InstantonFloer
