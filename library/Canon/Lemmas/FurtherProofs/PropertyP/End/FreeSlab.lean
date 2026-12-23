/-
The complement of a part of the slices of a neck is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart

/-!
# Free parts of twisted spaces with a neck

A perturbation on a neck of a twisted space which vanishes on a part of each slice, and on whole
slices at some times, vanishes on a connected part of the space.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isFreePart_compl`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Of two open sets which cover a connected space and have a connected intersection, both are
connected. -/
theorem isPreconnected_of_union_eq_univ {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    {W S : Set M} (hW : IsOpen W) (hS : IsOpen S) (h : W ∪ S = univ) (hWS : IsPreconnected (W ∩ S)) :
    IsPreconnected W := by
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → W ⊆ u ∪ v → W ∩ (u ∩ v) = ∅ → W ∩ S ⊆ u →
      W ⊆ u ∨ W ⊆ v := fun u v hu hv huv hd hs => by
    have h1 : univ ⊆ u ∩ W ∪ S ∪ v ∩ W := fun x _ => by
      rcases h.superset (mem_univ x) with hx | hx
      · exact (huv hx).imp (fun h2 => .inl ⟨h2, hx⟩) fun h2 => ⟨h2, hx⟩
      · exact .inl (.inr hx)
    have h2 : univ ∩ ((u ∩ W ∪ S) ∩ (v ∩ W)) = ∅ := eq_empty_of_forall_notMem
      fun x ⟨_, hx, hx'⟩ => notMem_empty x (hd ▸ ⟨hx'.2, hx.elim (fun h2 => h2.1)
        fun h2 => hs ⟨hx'.2, h2⟩, hx'.1⟩)
    refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
      ((hu.inter hW).union hS) (hv.inter hW) h1 h2).imp (fun h3 x hx => ?_)
        fun h3 x _ => (h3 (mem_univ x)).1
    exact (h3 (mem_univ x)).elim (fun h4 => h4.1) fun h4 => hs ⟨hx, h4⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 hWS u v hu hv (inter_subset_left.trans huv)
    (subset_empty_iff.1 fun x hx => hd.subset ⟨hx.1.1, hx.2⟩) with h1 | h1
  · exact key u v hu hv huv hd h1
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v]) h1).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [CompactSpace N] [PreconnectedSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {X : TwistedSpace} {O : Set ℝ} {τ : X → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) X} {K : Set ℝ} {L : Set N}
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist}

/-- **The complement of a part of the slices of a neck** is a free part of the space. -/
theorem IsProductPart.isFreePart_compl (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j)
    (hX : X.IsConnected) (hO : IsOpen O) (hO' : IsPreconnected O) (hK : IsCompact K) (hKO : K ⊂ O)
    (hL : IsClosed L) (hL' : L ≠ univ) (hLG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ L, g • y ∈ L)
    (hP : P.support ⊆ j '' (K ×ˢ L)) : IsFreePart X P (j '' (K ×ˢ L))ᶜ := by
  have := hX.preconnectedSpace_carrier
  have hsrc : ∀ t ∈ O, ∀ y, (t, y) ∈ j.source := fun t ht y => h.mem_source (p := (t, y)) ht
  have hc : IsCompact (j '' (K ×ˢ L)) := (hK.prod hL.isCompact).image_of_continuousOn
    (j.continuousOn.mono fun p hp => hsrc _ (hKO.1 hp.1) _)
  have hsub : K ×ˢ L ⊆ O ×ˢ univ := prod_mono hKO.1 (subset_univ L)
  refine ⟨hc.isClosed.isOpen_compl, ?_, ?_, disjoint_compl_left_iff_subset.2 hP, ?_⟩
  · refine isPreconnected_of_union_eq_univ hc.isClosed.isOpen_compl (S := j '' (O ×ˢ univ))
      (j.isOpen_image_of_subset_source (hO.prod isOpen_univ) fun p hp => hsrc _ hp.1 _)
      (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx =>
        image_mono hsub (not_not.1 hx)) ?_
    rw [inter_comm, ← sdiff_eq, ← InjOn.image_sdiff_subset
      (j.injOn.mono fun p hp => hsrc _ hp.1 _) hsub]
    refine IsPreconnected.image ?_ _ (j.continuousOn.mono fun p hp => hsrc _ hp.1.1 _)
    obtain ⟨t₁, ht₁, ht₁'⟩ := exists_of_ssubset hKO
    obtain ⟨y₁, hy₁⟩ := (ne_univ_iff_exists_notMem L).1 hL'
    refine isPreconnected_of_forall (t₁, y₁) fun p hp => ?_
    have h2 : ∀ t : ℝ, IsPreconnected (({t} : Set ℝ) ×ˢ (univ : Set N)) := fun t =>
      isPreconnected_singleton.prod isPreconnected_univ
    have h3 : ∀ y : N, IsPreconnected (O ×ˢ {y}) := fun y => hO'.prod isPreconnected_singleton
    by_cases hpK : p.1 ∈ K
    · have hpL : p.2 ∉ L := fun hpL => hp.2 ⟨hpK, hpL⟩
      refine ⟨O ×ˢ {p.2} ∪ {t₁} ×ˢ univ, ?_, .inr ⟨rfl, trivial⟩, .inl ⟨hp.1.1, rfl⟩,
        (h3 _).union (t₁, p.2) ⟨ht₁, rfl⟩ ⟨rfl, trivial⟩ (h2 _)⟩
      rintro r (⟨hr, hr'⟩ | ⟨hr, -⟩)
      · exact ⟨⟨hr, trivial⟩, fun h4 => hpL (mem_singleton_iff.1 hr' ▸ h4.2)⟩
      · rw [mem_singleton_iff] at hr
        exact ⟨⟨hr ▸ ht₁, trivial⟩, fun h4 => ht₁' (hr ▸ h4.1)⟩
    · refine ⟨{p.1} ×ˢ univ ∪ O ×ˢ {y₁}, ?_, .inr ⟨ht₁, rfl⟩, .inl ⟨rfl, trivial⟩,
        (h2 _).union (p.1, y₁) ⟨rfl, trivial⟩ ⟨hp.1.1, rfl⟩ (h3 _)⟩
      rintro r (⟨hr, -⟩ | ⟨hr, hr'⟩)
      · rw [mem_singleton_iff] at hr
        exact ⟨⟨hr ▸ hp.1.1, trivial⟩, fun h4 => hpK (hr ▸ h4.1)⟩
      · exact ⟨⟨hr, trivial⟩, fun h4 => hy₁ (mem_singleton_iff.1 hr' ▸ h4.2)⟩
  · rintro g x hx ⟨p, hp, hpx⟩
    refine hx ⟨(p.1, g⁻¹ • p.2), ⟨hp.1, hLG _ _ hp.2⟩, ?_⟩
    rw [h.smul _ _ _ (hKO.1 hp.1), Prod.mk.eta, hpx, inv_smul_smul]
  · obtain ⟨r, hr⟩ := hc.bddAbove_image X.isEndSystem.contMDiff.continuous.continuousOn
    exact ⟨r, fun x hx hx' => (hr (mem_image_of_mem _ hx')).not_gt hx⟩

end FurtherProofs.PropertyP
