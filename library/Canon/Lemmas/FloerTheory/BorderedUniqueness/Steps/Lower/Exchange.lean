/-
Connectedness of the complement after a piece of a closed set is exchanged across a region.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Exchanges across a region

Let a closed set be changed into another one across an open connected region whose boundary is in
the two sets.  If each new point has a connected outer side and the new points form a connected
set, if the removed points are limits of the region and a connected set off the new set joins the
region to its outside, then the complement of the new set is connected when that of the old one
is.  The conditions may be checked in an open piece of the space through a chart.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isPreconnected_compl_of_exchange`: the exchange.
* `FloerTheory.BorderedUniqueness.Lower.isPreconnected_compl_of_exchange_image`: through a piece.
-/

open Set Filter Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- **An exchange across a region** keeps the complement connected. -/
theorem isPreconnected_compl_of_exchange {C C' R : Set X} (hC : IsPreconnected Cᶜ)
    (hC' : IsClosed C') (hRo : IsOpen R) (hR : IsPreconnected R)
    (hRC : Disjoint R (C ∪ C')) (hcl : closure R ⊆ R ∪ C ∪ C')
    (hnew : IsPreconnected (C' \ C)) (hold : C \ C' ⊆ closure R)
    (hout : ∀ p ∈ C' \ C, ∃ U, IsOpen U ∧ p ∈ U ∧ Disjoint U C ∧
      IsPreconnected (U \ (R ∪ C')) ∧ p ∈ closure (U \ (R ∪ C')))
    (hacross : ∃ P, IsPreconnected P ∧ Disjoint P C' ∧ (P ∩ R).Nonempty ∧
      (P \ (R ∪ C)).Nonempty) :
    IsPreconnected C'ᶜ := by
  classical
  refine isPreconnected_of_forall_constant fun f hf => ?_
  obtain ⟨P, hP, hPC, ⟨r, hrP, hrR⟩, ⟨o, hoP, hoR⟩⟩ := hacross
  choose U hUo hpU hUC hUp hpc using hout
  have hsub : ∀ p hp, U p hp \ (R ∪ C') ⊆ C'ᶜ := fun p hp x hx h => hx.2 (Or.inr h)
  -- the value on the outer side does not depend on the new point
  let v : ↥(C' \ C) → Bool := fun p => f (closure_nonempty_iff.1 ⟨_, hpc p p.2⟩).some
  have hv : ∀ (p : ↥(C' \ C)), ∀ x ∈ U p p.2 \ (R ∪ C'), f x = v p := fun p x hx =>
    (hUp p p.2).constant (hf.mono (hsub p p.2)) hx (Nonempty.some_mem _)
  have hloc : ∀ p q : ↥(C' \ C), (q : X) ∈ U p p.2 → v q = v p := fun p q hq => by
    obtain ⟨x, hx, hxq⟩ := mem_closure_iff.1 (hpc q q.2) _ (hUo p p.2) hq
    exact (hv q x hxq).symm.trans (hv p x ⟨hx, hxq.2⟩)
  obtain ⟨V, hV⟩ : ∃ V, ∀ p, v p = V := by
    rcases isEmpty_or_nonempty ↥(C' \ C) with he | ⟨⟨p₀⟩⟩
    · exact ⟨f o, fun p => isEmptyElim p⟩
    refine ⟨v p₀, fun p => ?_⟩
    have := isPreconnected_iff_preconnectedSpace.1 hnew
    refine (IsLocallyConstant.iff_eventually_eq v).2 (fun p => ?_) |>.apply_eq_of_preconnectedSpace
      p p₀
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hUo p p.2).mem_nhds (hpU p p.2))] with q hq
    exact hloc p q hq
  set g : X → Bool := fun x => if x ∈ R ∪ C' then V else f x
  have hg : ContinuousOn g Cᶜ := fun x hx => ContinuousAt.continuousWithinAt <| by
    by_cases hxR : x ∈ R
    · refine (continuousAt_const (y := V)).congr ?_
      filter_upwards [hRo.mem_nhds hxR] with y hy
      exact (if_pos (Or.inl hy)).symm
    by_cases hxC' : x ∈ C'
    · refine (continuousAt_const (y := V)).congr ?_
      filter_upwards [(hUo x ⟨hxC', hx⟩).mem_nhds (hpU x ⟨hxC', hx⟩)] with y hy
      by_cases hyR : y ∈ R ∪ C'
      · exact (if_pos hyR).symm
      · exact ((if_neg hyR).trans ((hv ⟨x, hxC', hx⟩ y ⟨hy, hyR⟩).trans (hV _))).symm
    have hxcl : x ∉ closure R := fun h => by
      rcases hcl h with (h | h) | h
      exacts [hxR h, hx h, hxC' h]
    refine (hf.continuousAt (hC'.isOpen_compl.mem_nhds hxC')).congr ?_
    filter_upwards [(isClosed_closure.union hC').isOpen_compl.mem_nhds
      (show x ∉ closure R ∪ C' from fun h => h.elim hxcl hxC')] with y hy
    exact (if_neg fun h => hy (h.imp (fun h => subset_closure h) id)).symm
  have hrC : r ∉ C := fun h => disjoint_left.1 hRC hrR (Or.inl h)
  have hout : ∀ x ∈ Cᶜ \ (R ∪ C'), f x = V := fun x hx => by
    rw [← if_neg (c := x ∈ R ∪ C') (t := V) (e := f x) hx.2]
    exact (hC.constant hg hx.1 hrC).trans (if_pos (Or.inl hrR))
  have hfr : f r = V :=
    (hP.constant (hf.mono fun x hx h => disjoint_left.1 hPC hx h) hrP hoP).trans
      (hout o ⟨fun h => hoR (Or.inr h),
        fun h => h.elim (fun h => hoR (Or.inl h)) (disjoint_left.1 hPC hoP)⟩)
  have hin : ∀ x ∈ R ∪ C \ C', f x = V := fun x hx =>
    ((hR.subset_closure subset_union_left (union_subset subset_closure hold)).constant
      (hf.mono fun y hy h => hy.elim (fun hy => disjoint_left.1 hRC hy (Or.inr h))
        fun hy => hy.2 h) hx (Or.inl hrR)).trans hfr
  have hall : ∀ x ∈ C'ᶜ, f x = V := fun x hx => by
    by_cases hxC : x ∈ C
    · exact hin x (Or.inr ⟨hxC, hx⟩)
    by_cases hxR : x ∈ R
    · exact hin x (Or.inl hxR)
    · exact hout x ⟨hxC, fun h => h.elim hxR hx⟩
  exact fun x hx y hy => (hall x hx).trans (hall y hy).symm

/-- **An exchange read in a piece.**  The conditions may hold for the images of the sets in an
open piece outside which they agree. -/
theorem isPreconnected_compl_of_exchange_image [T2Space X] (e : OpenPartialHomeomorph X S)
    {F : Set S} (hFe : Fᶜ ⊆ e.target) {C C' : Set X}
    (hC : IsPreconnected Cᶜ) (hC' : IsClosed C')
    (hagree : ∀ x, (x ∈ e.source → e x ∈ F) → (x ∈ C ↔ x ∈ C')) {Γ Γ' R : Set S}
    (hΓ : ∀ p ∉ F, e.symm p ∈ C ↔ p ∈ Γ) (hΓ' : ∀ p ∉ F, e.symm p ∈ C' ↔ p ∈ Γ')
    (hRo : IsOpen R) (hR : IsPreconnected R) (hRC : Disjoint R (Γ ∪ Γ'))
    {K : Set S} (hK : IsCompact K) (hKF : Disjoint K F) (hRK : closure R ⊆ K)
    (hcl : closure R ⊆ R ∪ Γ ∪ Γ') (hnew : IsPreconnected (Γ' \ Γ))
    (hnewF : Disjoint (Γ' \ Γ) F) (hold : Γ \ Γ' ⊆ closure R)
    (hout : ∀ p ∈ Γ', p ∉ Γ ∪ F → ∃ U, IsOpen U ∧ p ∈ U ∧ Disjoint U (Γ ∪ F) ∧
      IsPreconnected (U \ (R ∪ Γ')) ∧ p ∈ closure (U \ (R ∪ Γ')))
    (hacross : ∃ P, IsPreconnected P ∧ Disjoint P (F ∪ Γ') ∧ (P ∩ R).Nonempty ∧
      (P \ (R ∪ Γ)).Nonempty) :
    IsPreconnected C'ᶜ := by
  have hRF : R ⊆ Fᶜ := fun p hp => disjoint_left.1 hKF (hRK (subset_closure hp))
  have hsymm : ∀ {A : Set S}, A ⊆ Fᶜ → ContinuousOn e.symm A := fun hA =>
    e.continuousOn_symm.mono (hA.trans hFe)
  -- a point off the kept part is the image of one of the piece
  have hpre : ∀ x, ¬ (x ∈ C ↔ x ∈ C') → ∃ p, p ∉ F ∧ e.symm p = x := fun x hx => by
    by_contra h
    exact hx (hagree x fun hs => by_contra fun hF' => h ⟨e x, hF', e.left_inv hs⟩)
  have hdiff : C' \ C = e.symm '' (Γ' \ Γ) := by
    apply Subset.antisymm
    · rintro x ⟨hx', hx⟩
      obtain ⟨p, hp, rfl⟩ := hpre x fun h => hx (h.2 hx')
      exact mem_image_of_mem _ ⟨(hΓ' p hp).1 hx', fun h => hx ((hΓ p hp).2 h)⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hpF := disjoint_left.1 hnewF hp
      exact ⟨(hΓ' p hpF).2 hp.1, fun h => hp.2 ((hΓ p hpF).1 h)⟩
  have hclR : closure (e.symm '' R) = e.symm '' closure R := by
    have hsub : closure R ⊆ Fᶜ := fun p hp => disjoint_left.1 hKF (hRK hp)
    exact ((hK.of_isClosed_subset isClosed_closure hRK).image_of_continuousOn (hsymm hsub))
      |>.isClosed.closure_subset_iff.2 (image_mono subset_closure) |>.antisymm
      (hsymm hsub).image_closure
  refine isPreconnected_compl_of_exchange hC hC'
    (e.isOpen_image_symm_of_subset_target hRo (hRF.trans hFe)) (hR.image _ (hsymm hRF))
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ (h | h)
    exacts [disjoint_left.1 hRC hp (Or.inl ((hΓ p (hRF hp)).1 h)),
      disjoint_left.1 hRC hp (Or.inr ((hΓ' p (hRF hp)).1 h))]
  · rw [hclR]
    rintro _ ⟨p, hp, rfl⟩
    have hpF := disjoint_left.1 hKF (hRK hp)
    rcases hcl hp with (h | h) | h
    exacts [Or.inl (Or.inl (mem_image_of_mem _ h)), Or.inl (Or.inr ((hΓ p hpF).2 h)),
      Or.inr ((hΓ' p hpF).2 h)]
  · rw [hdiff]
    exact hnew.image _ (hsymm fun p hp => disjoint_left.1 hnewF hp)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨p, hp, rfl⟩ := hpre x fun h => hx' (h.1 hx)
    rw [hclR]
    exact mem_image_of_mem _ (hold ⟨(hΓ p hp).1 hx, fun h => hx' ((hΓ' p hp).2 h)⟩)
  · rw [hdiff]
    rintro _ ⟨p, hp, rfl⟩
    have hpF := disjoint_left.1 hnewF hp
    obtain ⟨U, hUo, hpU, hUd, hUp, hpc⟩ := hout p hp.1 fun h => h.elim hp.2 hpF
    have hUF : U ⊆ Fᶜ := fun q hq h => disjoint_left.1 hUd hq (Or.inr h)
    have himg : e.symm '' U \ (e.symm '' R ∪ C') = e.symm '' (U \ (R ∪ Γ')) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨q, hq, rfl⟩, h⟩
        exact mem_image_of_mem _ ⟨hq, fun h' => h (h'.imp (mem_image_of_mem _)
          (hΓ' q (hUF hq)).2)⟩
      · rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hq, ?_⟩
        rintro (⟨q', hR', he⟩ | h)
        · exact hq' (Or.inl (e.symm.injOn (hFe (hRF hR')) (hFe (hUF hq)) he ▸ hR'))
        · exact hq' (Or.inr ((hΓ' q (hUF hq)).1 h))
    refine ⟨e.symm '' U, e.isOpen_image_symm_of_subset_target hUo (hUF.trans hFe),
      mem_image_of_mem _ hpU, ?_, ?_, ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ h
      exact disjoint_left.1 hUd hq (Or.inl ((hΓ q (hUF hq)).1 h))
    · rw [himg]
      exact hUp.image _ (hsymm (sdiff_subset.trans hUF))
    · rw [himg]
      exact ((e.continuousAt_symm (hFe hpF)).continuousWithinAt).mem_closure_image hpc
  · obtain ⟨P, hP, hPd, ⟨r, hrP, hrR⟩, ⟨o, hoP, hoR⟩⟩ := hacross
    have hPF : P ⊆ Fᶜ := fun q hq h => disjoint_left.1 hPd hq (Or.inl h)
    refine ⟨e.symm '' P, hP.image _ (hsymm hPF), ?_,
      ⟨e.symm r, mem_image_of_mem _ hrP, mem_image_of_mem _ hrR⟩,
      ⟨e.symm o, mem_image_of_mem _ hoP, ?_⟩⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ h
      exact disjoint_left.1 hPd hq (Or.inr ((hΓ' q (hPF hq)).1 h))
    · rintro (⟨q, hq, he⟩ | h)
      · exact hoR (Or.inl (e.symm.injOn (hFe (hRF hq)) (hFe (hPF hoP)) he ▸ hq))
      · exact hoR (Or.inr ((hΓ o (hPF hoP)).1 h))

end FloerTheory.BorderedUniqueness.Lower

end
