/-
Any code of a diagram lies in any code of a diagram into which its curves are embedded.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Transfer

/-!
# An arc has two ends

An embedding of surfaces that carries curves to curves carries each arc of a code to an arc of a
code of the second diagram: were it another arc, three ends would lie on one connected piece of a
circle without crossings.  Hence the first code lies in the second as soon as the regions of the
base points correspond and fill up the surroundings of the further circles.

## Main results

* `edge_eq_of_startsAlong`: arcs go to arcs.
* `exists_isCodeEmbedding`: the first code lies in the second.
-/

open Set Metric Filter Topology Function HeegaardFloer BorderedFloer
open BorderedFloer.CodeGluing (cornerSet_subset_diff mem_iff_of_mem_cornerSet)
open scoped Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M]
  [ChartedSpace ℂ M'] [RiemannSurface M'] {g g' m m' : ℕ}
  {f : OpenPartialHomeomorph M M'} {τ : Fin g → Fin g'} {υ : Fin (g + 1) → Fin (g' + 1)}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {a' : Fin g' → Circle → M'} {b' : Fin (g' + 1) → Circle → M'} {l' : Fin 2 → Circle → M'}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph (univ : Set M) ℂ} {w : M}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
  {low' : Fin m' → Fin g' ⊕ Fin 2} {up' : Fin m' → Fin (g' + 1)}
  {P' : Finset (Fin m' × ZMod 4)}
  {pt' : Fin m' → M'} {c' : Fin m' → OpenPartialHomeomorph (univ : Set M') ℂ} {w' : M'}
  (hf : IsCurveEmbedding f a b l a' b' l' τ υ)
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
  (h' : IsBorderedCodeAt univ a' b' l' p₀' edge' low' up' P' pt' c' w')
  (hsys' : IsCurveSystem a' b' l')

include hf h h' hsys'

/-- **Arcs go to arcs.** -/
theorem edge_eq_of_startsAlong {ι : Fin m → Fin m'} {r : Fin m → ZMod 4} (hinj : Injective ι)
    (hmap : ∀ (p : Fin m) (j : ZMod 4) (η : ℝ → M), StartsAlong (flatChart (c p)) j η →
      StartsAlong (flatChart (c' (ι p))) (j + r p) (f ∘ η))
    (d : Fin m × ZMod 4) : edge' (cornerMap ι r d) = cornerMap ι r (edge d) := by
  by_contra hne
  set D' := fun q => flatChart (c' q)
  have hD' : ∀ q, (D' q).target = ball 0 1 := flatChart_target_eq h'
  obtain ⟨η, hc, hη, hs, hs'⟩ := exists_arc h d
  set d' := cornerMap ι r d with hd'
  obtain ⟨η', hc', hη', ht, ht'⟩ := exists_arc h' d'
  have hsrc : MapsTo η (Ioo 0 1) f.source := fun t ht => hf.subset_source (hη ht).1
  have hc₁ : ContinuousOn (f ∘ η) (Ioo 0 1) :=
    f.continuousOn.comp (hc.mono Ioo_subset_Icc_self) hsrc
  have hflip : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  set C₁ := (f ∘ η) '' Ioo 0 1
  set C₂ := η' '' Ioo 0 1
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := (hmap _ _ _ hs).exists_endRay_subset (hD' _) one_pos hc₁
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := (hmap _ _ _ hs').exists_endRay_subset (hD' _) one_pos
    (hc₁.comp (continuousOn_const.sub continuousOn_id) hflip)
  obtain ⟨δ₀', hδ₀', hsub₀'⟩ :=
    ht.exists_endRay_subset (hD' _) one_pos (hc'.mono Ioo_subset_Icc_self)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := ht'.exists_endRay_subset (hD' _) one_pos
    ((hc'.mono Ioo_subset_Icc_self).comp (continuousOn_const.sub continuousOn_id) hflip)
  -- the three ends
  set e : Fin 3 → Fin m' × ZMod 4 := ![d', cornerMap ι r (edge d), edge' d'] with he
  set δ : Fin 3 → ℝ := ![δ₀, δ₁, δ₂] with hδdef
  have hδ : ∀ i, δ i ∈ Ioc 0 1 := by
    intro i
    fin_cases i <;> assumption
  have hed : ∀ d, edge d ≠ d := fun d => (h.2.2.2.2.2.1 d).2.1
  have hrinj : Injective (cornerMap ι r) := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    have hp : x.1 = y.1 := hinj h1
    refine Prod.ext hp (add_right_cancel (h2.trans ?_))
    rw [show (cornerMap ι r y).2 = y.2 + r y.1 from rfl, hp]
  have heinj : Injective e := by
    have h01 : d' ≠ cornerMap ι r (edge d) := fun e => hed d (hrinj e).symm
    have h02 : d' ≠ edge' d' := (h'.2.2.2.2.2.1 d').2.1.symm
    have h12 : cornerMap ι r (edge d) ≠ edge' d' := fun e => hne e.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [he, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hij ⊢
  have hC : IsPreconnected (C₁ ∪ C₂) := by
    have hs₀ : 0 < min δ₀ δ₀' := lt_min hδ₀.1 hδ₀'.1
    refine IsPreconnected.union
      ((D' d'.1).symm (((min δ₀ δ₀' / 2 : ℝ) : ℂ) * Complex.I ^ d'.2.val)) ?_ ?_
      (isPreconnected_Ioo.image _ hc₁)
      (isPreconnected_Ioo.image _ (hc'.mono Ioo_subset_Icc_self))
    · exact hsub₀ ⟨_, ⟨half_pos hs₀, (half_lt_self hs₀).trans_le (min_le_left _ _)⟩, rfl⟩
    · exact hsub₀' ⟨_, ⟨half_pos hs₀, (half_lt_self hs₀).trans_le (min_le_right _ _)⟩, rfl⟩
  -- the piece is on the curves without crossings
  have hCK : C₁ ∪ C₂ ⊆ (⋃ k : (Fin g' ⊕ Fin 2) ⊕ Fin (g' + 1),
      range (Sum.elim (Sum.elim a' l') b' k)) \ range pt' := by
    have hcur : ∀ y ∈ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j)),
        y ∈ ⋃ k : (Fin g' ⊕ Fin 2) ⊕ Fin (g' + 1),
        range (Sum.elim (Sum.elim a' l') b' k) := by
      rintro y (hy | hy)
      · obtain ⟨k, hk⟩ := exists_mem_alphaCurves hy
        exact mem_iUnion.2 ⟨.inl k, hk⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨.inr j, hj⟩
    rintro y (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨hcr, hpt⟩ := hη ht
      refine ⟨hcur _ (hcr.imp (hf.mem_alpha_iff (hsrc ht)).2 (hf.mem_beta_iff (hsrc ht)).2), ?_⟩
      rintro ⟨q, hq⟩
      obtain ⟨p, hp⟩ := exists_pt_eq hf h h' (q := q) (hq ▸ f.map_source (hsrc ht))
      exact hpt ⟨p, f.injOn (hf.subset_source (pt_mem h p)) (hsrc ht) (hp.trans hq)⟩
    · exact ⟨hcur _ (hη' ht).1, (hη' ht).2⟩
  refine false_of_three_germs (γ := Sum.elim (Sum.elim a' l') b') ?_ ?_ hC hCK
    (G := fun i => endRay (D' (e i).1) (e i).2 (δ i)) (x := fun i => pt' (e i).1) (fun i => ?_)
    fun i j hij hx => ?_
  · rintro ((i | s) | j)
    exacts [hsys'.alpha i, hsys'.loop s, hsys'.beta j]
  · rintro (k | j) (k' | j') hkk y ⟨hy, hy'⟩
    · by_cases h0 : y = l' 0 1
      · exact ⟨p₀', h'.1.2.1.trans h0.symm⟩
      · exact absurd (congrArg Sum.inl (hsys'.eq_of_mem hy hy' h0)) hkk
    · exact (h'.1.2.2.2 y).2 (.inr ⟨mem_alphaCurves hy, mem_iUnion.2 ⟨j', hy'⟩⟩)
    · exact (h'.1.2.2.2 y).2 (.inr ⟨mem_alphaCurves hy', mem_iUnion.2 ⟨j, hy⟩⟩)
    · exact (disjoint_left.1
        (hsys'.beta_disjoint fun e => hkk (congrArg Sum.inr e)) hy hy').elim
  · refine ⟨isPreconnected_endRay (hD' _) (hδ i).2, ?_, ?_, mem_range_self _⟩
    · fin_cases i
      · exact hsub₀.trans subset_union_left
      · rintro _ hy
        obtain ⟨t, ht, rfl⟩ := hsub₁ hy
        exact .inl ⟨1 - t, hflip ht, rfl⟩
      · rintro _ hy
        obtain ⟨t, ht, rfl⟩ := hsub₂ hy
        exact .inr ⟨1 - t, hflip ht, rfl⟩
    · rw [← flatChart_symm_zero h' (e i).1]
      exact centre_mem_closure_endRay (hD' _) (hδ i).1
  · have h1 : (e i).1 = (e j).1 := h'.1.1 hx
    have h2 : (e i).2 ≠ (e j).2 := fun e2 => hij (heinj (Prod.ext h1 e2))
    simp only [h1]
    exact disjoint_endRay (hD' _) h2 (hδ j).2 (hδ i).2

variable [RiemannSurface M] (hsys : IsCurveSystem a b l) (hl : l 1 1 = l 0 1)
include hsys hl

/-- **The first code lies in the second.** -/
theorem exists_isCodeEmbedding
    (hw : ∀ y ∈ f.source, y ∉ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j)) →
      (f y ∈ region univ (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j))) w' ↔
        y ∈ region univ (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j))) w))
    (hnew : ∀ y ∈ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j)), y ∉ f.target →
      ∀ᶠ x in 𝓝 y, x ∉ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j)) →
        x ∈ region univ (((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ∪ (⋃ j, range (b' j))) w') :
    ∃ ι r, IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' ι r τ υ := by
  choose ι ρ e hι hι0 he he0 hrad hk hre him using exists_sign hf h h' hsys hl
  have hinj : Injective ι := fun p p' hp => h.1.1 <|
    f.injOn (hf.subset_source (pt_mem h p)) (hf.subset_source (pt_mem h p'))
      (by rw [← hι, ← hι, hp])
  have hext : ι p₀ = p₀' := (hι0 p₀).2 rfl
  have hout : ∀ q, q ∉ range ι → pt' q ∉ f.target := fun q hq hm => by
    obtain ⟨p, hp⟩ := exists_pt_eq hf h h' hm
    exact hq ⟨p, h'.1.1 (by rw [hι, hp])⟩
  have hin : ∀ p, pt' (ι p) ∈ f.target := fun p =>
    hι p ▸ f.map_source (hf.subset_source (pt_mem h p))
  have hne : ∀ q, q ∉ range ι → q ≠ p₀' := fun q hq e => hq ⟨p₀, hext.trans e.symm⟩
  refine ⟨ι, fun p => halfTurn (e p),
    { injective := hinj
      low_injective := hf.low_injective
      up_injective := hf.up_injective
      extra := hext
      turn_extra := by simp [halfTurn, he0 p₀ rfl]
      turn := fun p => halfTurn_cases _
      edge_eq := edge_eq_of_startsAlong hf h h' hsys' hinj fun p j η hη =>
        hη.map (hrad p) (flatChart_target_eq h p) (flatChart_target_eq h' _)
          (by rw [flatChart_symm_zero h, flatChart_symm_zero h', hι]) (hk p) (he p) (hre p) (him p)
      mem_iff := fun d => ?_
      further_mem := fun d hd => ?_
      low_eq := fun p hp => ?_
      up_eq := fun p hp => ?_
      further_low := fun q hq => ?_
      further_up := fun q hq => ?_
      unique_low := fun i hi => ?_
      unique_up := fun j hj => ?_ }⟩
  · obtain ⟨z, hzs, hz⟩ := exists_mem_sector_ball d.2 (hk d.1).pos
    have hx : (flatChart (c d.1)).symm z ∈ cornerSet (c d.1) d.2 := mem_image_of_mem _ hzs
    have hfx : f ((flatChart (c d.1)).symm z) ∈
        cornerSet (c' (ι d.1)) (d.2 + halfTurn (e d.1)) := by
      rw [← (hrad d.1).symm_transitionMap hz]
      exact mem_image_of_mem _ (mem_sector_of_signs (he d.1) (hre d.1) (him d.1) hzs hz
        (mem_ball_zero_iff.1 ((hrad d.1).transitionMap_mem (flatChart_target_eq h' _) hz)))
    exact (mem_iff_of_mem_cornerSet h' (cornerMap ι (fun p => halfTurn (e p)) d) hfx).trans
      ((hw _ ((hrad d.1).2 z hz).1 (cornerSet_subset_diff h d hx).2).trans
        (mem_iff_of_mem_cornerSet h d hx).symm)
  · have hev := hnew _ (pt_mem h' d.1) (hout _ hd)
    rw [← flatChart_symm_zero h' d.1] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (((flatChart (c' d.1)).continuousAt_symm (by
        rw [flatChart_target_eq h']; exact mem_ball_self one_pos)).tendsto.eventually hev)
    obtain ⟨z, hzs, hz⟩ := exists_mem_sector_ball d.2 hδ
    have hx : (flatChart (c' d.1)).symm z ∈ cornerSet (c' d.1) d.2 := mem_image_of_mem _ hzs
    exact (mem_iff_of_mem_cornerSet h' d hx).2 (hball hz (cornerSet_subset_diff h' d hx).2)
  · have hne' : ι p ≠ p₀' := fun e => hp ((hι0 p).1 e)
    obtain ⟨u, hu⟩ := (h'.2.1 _ hne').1
    obtain ⟨v, hv⟩ := (h.2.1 p hp).1
    refine hsys'.eq_of_mem ⟨u, hu⟩ ?_ (pt_mem_inter h' hne').1
    rw [← hf.image_curve, hι]
    exact mem_image_of_mem f ⟨v, hv⟩
  · have hne' : ι p ≠ p₀' := fun e => hp ((hι0 p).1 e)
    obtain ⟨u, hu⟩ := (h'.2.1 _ hne').2
    obtain ⟨v, hv⟩ := (h.2.1 p hp).2
    by_contra hup
    refine disjoint_left.1 (hsys'.beta_disjoint hup) ⟨u, hu⟩ ?_
    rw [← hf.beta_image, hι]
    exact mem_image_of_mem f ⟨v, hv⟩
  · obtain ⟨u, hu⟩ := (h'.2.1 q (hne q hq)).1
    rcases hl' : low' q with i | s <;> rw [hl'] at hu
    · refine ⟨i, ?_, rfl⟩
      rintro ⟨k, rfl⟩
      obtain ⟨x, hx, hxe⟩ : pt' q ∈ f '' range (a k) := by
        rw [hf.alpha_image]; exact ⟨u, hu⟩
      exact hout q hq (hxe ▸ f.map_source
        (hf.subset_source (.inl (mem_alphaCurves (k := .inl k) hx))))
    · obtain ⟨x, hx, hxe⟩ : pt' q ∈ f '' range (l s) := by
        rw [hf.image_loop]; exact ⟨u, hu⟩
      exact absurd (hxe ▸ f.map_source
        (hf.subset_source (.inl (mem_alphaCurves (k := .inr s) hx)))) (hout q hq)
  · rintro ⟨k, hk'⟩
    obtain ⟨u, hu⟩ := (h'.2.1 q (hne q hq)).2
    obtain ⟨x, hx, hxe⟩ : pt' q ∈ f '' range (b k) := by
      rw [hf.beta_image, hk']; exact ⟨u, hu⟩
    exact hout q hq (hxe ▸ f.map_source (hf.subset_source (.inr (mem_iUnion.2 ⟨k, hx⟩))))
  · obtain ⟨y, ⟨hya, hyb⟩, huniq⟩ := hf.alpha_meet i hi
    obtain ⟨q, rfl⟩ :=
      (h'.1.2.2.2 y).2 (.inr ⟨mem_alphaCurves (k := .inl i) hya, hyb⟩)
    have hq0 : q ≠ p₀' := fun e =>
      disjoint_left.1 (hsys'.alpha_loop i 0) hya ⟨1, by rw [e, h'.1.2.1]⟩
    have hqι : q ∉ range ι := by
      rintro ⟨p, rfl⟩
      exact disjoint_left.1 (hf.further_alpha i hi) hya (hin p)
    refine ⟨q, ⟨hqι, hsys'.eq_of_mem (k' := .inl i) (h'.2.1 q hq0).1 hya
      (pt_mem_inter h' hq0).1⟩, fun q' hq' => h'.1.1 (huniq _ ⟨?_, ?_⟩)⟩
    · have := (h'.2.1 q' (hne q' hq'.1)).1
      rwa [hq'.2] at this
    · exact (pt_mem_inter h' (hne q' hq'.1)).2.2
  · obtain ⟨y, ⟨hyb, hya⟩, huniq⟩ := hf.beta_meet j hj
    obtain ⟨q, rfl⟩ := (h'.1.2.2.2 y).2 (.inr ⟨hya, mem_iUnion.2 ⟨j, hyb⟩⟩)
    have hq0 : q ≠ p₀' := fun e => (e ▸ h'.1.2.2.1) (mem_iUnion.2 ⟨j, hyb⟩)
    have hqι : q ∉ range ι := by
      rintro ⟨p, rfl⟩
      exact disjoint_left.1 (hf.further_beta j hj) hyb (hin p)
    refine ⟨q, ⟨hqι, ?_⟩, fun q' hq' => h'.1.1 (huniq _ ⟨?_, ?_⟩)⟩
    · by_contra hup
      exact disjoint_left.1 (hsys'.beta_disjoint hup) (h'.2.1 q hq0).2 hyb
    · have := (h'.2.1 q' (hne q' hq'.1)).2
      rwa [hq'.2] at this
    · exact (pt_mem_inter h' (hne q' hq'.1)).2.1

end FloerTheory.BorderedUniqueness.Stabilised

end
