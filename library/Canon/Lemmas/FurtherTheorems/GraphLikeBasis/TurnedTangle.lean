/-
A band of a tangle which joins two neighbouring strands of a cable, turned back in the collar.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LowArch
import Canon.Lemmas.FurtherNotions.PointAction.WideIntervals
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.WRT.BandedPoints

/-!
# Turnbacks put in the collar

Let a band of a tangle join two neighbouring strands of the cable of a banded point.  It can be
taken out and replaced by a low arch in the collar; then the tangle has a turnback.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_turnedTangle`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT WRT.CollarArch FurtherNotions.JointFaithful

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {T : Set H.toBordismB.carrier} {n m : ℕ} {b : Fin n → ℝ × ℝ → H.toBordismB.carrier}
  {a : Fin m → ℝ × ℝ → H.toBordismB.carrier} {i : Fin P.count} {k k' : Fin (P.colour i)}

/-- The band `j` of the tangle joins the strands `k` and `k'` of the banded point `i`. -/
def JoinsStrands (P : BandedPoints S) (H : ExtendedBordismB E S)
    (f : ℝ × ℝ → H.toBordismB.carrier) (e : Bool) (i : Fin P.count) (k k' : Fin (P.colour i)) :
    Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1,
    endGerm f e (0, t) = H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableStrand _ k t)) ∧
    endGerm f e (1, t) =
      H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableStrand _ k' (-t)))

/-- The part of a tangle over two neighbouring strands near the boundary. -/
theorem exists_outCollar_mem_iff (hT : P.IsTangle H.toBordismB.outCollar T)
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => H.toBordismB.outCollar (halfLineMk 0, P.cable l t)) b a)
    (hTp : T = bandSet b ∪ arcSet a) {j : Fin m} {e : Bool}
    (hj : JoinsStrands P H (a j) e i k k') :
    ∃ ε > 0, ∀ r ∈ Ico 0 ε, ∀ y,
      (H.toBordismB.outCollar (halfLineMk r, y) ∈ T ↔ y ∈ P.cableSet) ∧
      (H.toBordismB.outCollar (halfLineMk r, y) ∈ a j '' domain ↔
        ∃ t ∈ Icc (-1 : ℝ) 1, P.interval i (cableStrand _ k t) = y ∨
          P.interval i (cableStrand _ k' t) = y) := by
  obtain ⟨-, ε, hε, hT⟩ := hT
  have hcoll : ∀ r ∈ Ico 0 ε, ∀ y, H.toBordismB.outCollar (halfLineMk r, y) ∈ T ↔
      y ∈ P.cableSet := fun r hr y => hT (halfLineMk r, y) (by
    rw [halfLineCoord_mk_of_nonneg hr.1]
    exact hr.2)
  refine ⟨ε, hε, fun r hr y => ⟨hcoll r hr y, ?_⟩⟩
  obtain ⟨R, hR, hd, hTR⟩ := hp.exists_isClosed_rest j
  have hA : IsClosed (a j '' domain) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hp.2.2.1 j).continuousOn).isClosed
  -- the ends of the band
  have hbot : ∀ y, H.toBordismB.outCollar (halfLineMk 0, y) ∈ a j '' domain ↔
      ∃ t ∈ Icc (-1 : ℝ) 1, P.interval i (cableStrand _ k t) = y ∨
        P.interval i (cableStrand _ k' t) = y := by
    intro y
    constructor
    · rintro ⟨q, hq, h⟩
      have hb : a j q ∈ regionBoundary (𝓡∂ (2 + 1)) univ := by
        refine Or.inr ⟨mem_univ _, ?_⟩
        rw [h, H.toBordismB.boundary_eq]
        exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      have hq' := (endFlip_fst_eq_iff e q).2 ((hp.2.2.2.2.2.2.1 j q hq).2.1 hb)
      have hm : endFlip e q ∈ domain := endFlip_mem hq
      rw [← endFlip_endFlip e q, ← endGerm_apply (a j) e] at h
      rcases hq' with h0 | h0
      · rw [← Prod.mk.eta (p := endFlip e q), h0, (hj _ hm.2).1] at h
        exact ⟨_, hm.2, Or.inl (Prod.mk.inj (H.toBordismB.injective_outCollar h)).2⟩
      · rw [← Prod.mk.eta (p := endFlip e q), h0, (hj _ hm.2).2] at h
        exact ⟨_, ⟨neg_le_neg hm.2.2, neg_le.2 hm.2.1⟩,
          Or.inr (Prod.mk.inj (H.toBordismB.injective_outCollar h)).2⟩
    · rintro ⟨t, ht, rfl | rfl⟩
      · rw [← (hj t ht).1, endGerm_apply]
        exact ⟨_, endFlip_mem ⟨by simp, ht⟩, rfl⟩
      · have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
        rw [← neg_neg t, ← (hj _ ht').2, endGerm_apply]
        exact ⟨_, endFlip_mem ⟨by simp, ht'⟩, rfl⟩
  -- vertical segments over the strands
  have hvert : y ∈ P.cableSet → (H.toBordismB.outCollar (halfLineMk r, y) ∈ a j '' domain ↔
      H.toBordismB.outCollar (halfLineMk 0, y) ∈ a j '' domain) := by
    intro hy
    set V : Set H.toBordismB.carrier :=
      (fun r' => H.toBordismB.outCollar (halfLineMk r', y)) '' Icc 0 r
    have hV : IsPreconnected V := isPreconnected_Icc.image _
      (H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)).continuousOn
    have hVT : V ⊆ a j '' domain ∪ R := by
      rintro _ ⟨r', hr', rfl⟩
      exact hTR (hTp ▸ (hcoll r' ⟨hr'.1, hr'.2.trans_lt hr.2⟩ y).2 hy)
    have h0 : H.toBordismB.outCollar (halfLineMk 0, y) ∈ V := ⟨0, ⟨le_rfl, hr.1⟩, rfl⟩
    have h1 : H.toBordismB.outCollar (halfLineMk r, y) ∈ V := ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hV _ _ hA hR hVT
      (by rw [hd.inter_eq, inter_empty]) with h | h
    · exact iff_of_true (h h1) (h h0)
    · exact iff_of_false (fun h' => disjoint_left.1 hd h' (h h1))
        fun h' => disjoint_left.1 hd h' (h h0)
  have hAT : a j '' domain ⊆ T := by
    rw [hTp]
    rintro _ ⟨q, hq, rfl⟩
    exact Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  rw [← hbot]
  constructor
  · intro h
    exact (hvert ((hcoll r hr y).1 (hAT h))).1 h
  · intro h
    exact (hvert ((hcoll 0 ⟨le_rfl, hε⟩ y).1 (hAT h))).2 h

/-- The part of the bands across which the parameter is in `Y`. -/
def bandLines {X : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → X) (a : Fin m → ℝ × ℝ → X) (Y : Set ℝ) :
    Set X :=
  (⋃ i, b i '' (univ ×ˢ Y)) ∪ ⋃ j, a j '' (Icc 0 1 ×ˢ Y)

/-- The bands are the part for the whole width. -/
theorem bandLines_Icc {X : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → X) (a : Fin m → ℝ × ℝ → X) :
    bandLines b a (Icc (-1) 1) = bandSet b ∪ arcSet a := by
  ext x
  simp only [bandLines, bandSet, arcSet, abs_le, mem_union, mem_iUnion, mem_image, mem_prod,
    mem_univ, true_and, mem_Icc, Prod.exists, and_assoc, mem_ofPred_eq]

/-- The centre lines are the part for the middle. -/
theorem bandLines_zero {X : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → X) (a : Fin m → ℝ × ℝ → X) :
    bandLines b a {0} =
      {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} := by
  ext x
  simp [bandLines, and_assoc]

/-- The lines when one rectangle is replaced. -/
theorem bandLines_update {k : ℕ} {ξ : Fin k → ℝ → H.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) (j : Fin m) (f : ℝ × ℝ → H.toBordismB.carrier)
    {Y : Set ℝ} (hY : Y ⊆ Icc (-1) 1) :
    bandLines b (update a j f) Y =
      (bandLines b a Y \ a j '' (Icc 0 1 ×ˢ Y)) ∪ f '' (Icc 0 1 ×ˢ Y) := by
  have hm : ∀ {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ) 1 ×ˢ Y → q ∈ domain := fun hq => ⟨hq.1, hY hq.2⟩
  ext x
  constructor
  · rintro (hx | hx)
    · refine Or.inl ⟨Or.inl hx, ?_⟩
      obtain ⟨i, ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 hx
      rintro ⟨q', hq', h⟩
      exact hp.2.2.2.2.2.1 i j q.1 q.2 (abs_le.2 (hY hq.2)) q' (hm hq') h.symm
    · obtain ⟨j', ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 hx
      by_cases hj : j' = j
      · subst hj
        rw [update_self]
        exact Or.inr ⟨q, hq, rfl⟩
      · rw [update_of_ne hj]
        refine Or.inl ⟨Or.inr (mem_iUnion.2 ⟨j', q, hq, rfl⟩), ?_⟩
        rintro ⟨q', hq', h⟩
        exact hj (hp.2.2.2.2.1 j j' q' (hm hq') q (hm hq) h).1.symm
  · rintro (⟨hx | hx, hxj⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨j', ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 hx
      have hj : j' ≠ j := fun hj => hxj (hj ▸ ⟨q, hq, rfl⟩)
      exact Or.inr (mem_iUnion.2 ⟨j', q, hq, by rw [update_of_ne hj]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, q, hq, by rw [update_self]⟩)

/-- **Turnbacks put in the collar.**  A band which joins two neighbouring strands of a cable is
replaced by a low arch. -/
theorem exists_turnedTangle [IsEmpty E.surface.carrier] (hT : P.IsTangle H.toBordismB.outCollar T)
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => H.toBordismB.outCollar (halfLineMk 0, P.cable l t)) b a)
    (hTp : T = bandSet b ∪ arcSet a) (hk : (k : ℕ) + 1 = k') {j : Fin m} {e : Bool}
    (hj : JoinsStrands P H (a j) e i k k') {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioo 0 δ₀, ∃ (T' K' : Set H.toBordismB.carrier)
      (hT' : P.IsTangle H.toBordismB.outCollar T'),
      Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
        (fun l t => H.toBordismB.outCollar (halfLineMk 0, P.cable l t)) T' K' ∧
      Disjoint (lowArch H.toBordismB P i k δ '' domain) (T \ a j '' domain) ∧
      T' ⊆ T ∪ lowArch H.toBordismB P i k δ '' domain ∧
      K' = (bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0})) ∪
        lowArch H.toBordismB P i k δ '' (Icc 0 1 ×ˢ {0}) ∧
      PointFilling.HasTurnback (⟨⟨E, inferInstance⟩, H, T', hT'⟩ : PointFilling P) := by
  obtain ⟨ε, hε, hcoll⟩ := exists_outCollar_mem_iff hT hp hTp hj
  have hδ : 0 < min δ₀ ε / 2 := half_pos (lt_min hδ₀ hε)
  have hδ1 : min δ₀ ε / 2 < δ₀ := (half_lt_self (lt_min hδ₀ hε)).trans_le (min_le_left _ _)
  have hδ2 : min δ₀ ε / 2 < ε := (half_lt_self (lt_min hδ₀ hε)).trans_le (min_le_right _ _)
  refine ⟨min δ₀ ε / 2, ⟨hδ, hδ1⟩, ?_⟩
  generalize min δ₀ ε / 2 = δ at hδ hδ1 hδ2
  set L := lowArch H.toBordismB P i k δ with hL
  have hLs := contMDiffOn_lowArch H.toBordismB hk hδ
  -- over the two strands and what is between them only the band is near the boundary
  have hbox : ∀ r ∈ Icc 0 δ, ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      H.toBordismB.outCollar (halfLineMk r, P.interval i u) ∈ T →
        H.toBordismB.outCollar (halfLineMk r, P.interval i u) ∈ a j '' domain := by
    intro r hr u hu h
    have hr' : r ∈ Ico 0 ε := ⟨hr.1, hr.2.trans_lt hδ2⟩
    obtain ⟨l, t, ht, hl⟩ := ((hcoll r hr' _).1).1 h
    refine ((hcoll r hr' _).2).2 ⟨t, ht, ?_⟩
    rw [← hl]
    rcases eq_or_eq_of_cable_eq hk ht hu hl with rfl | rfl
    · exact Or.inl (by unfold BandedPoints.cable; rw [Equiv.symm_apply_apply])
    · exact Or.inr (by unfold BandedPoints.cable; rw [Equiv.symm_apply_apply])
  have hLbox : ∀ q ∈ domain, ∃ r ∈ Icc 0 δ, ∃ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      L q = H.toBordismB.outCollar (halfLineMk r, P.interval i u) := fun q hq =>
    ⟨_, ⟨mul_nonneg hδ.le (height_mem hq).1, mul_le_of_le_one_right hδ.le (height_mem hq).2⟩, _,
      pairPlace_mem hk hq, rfl⟩
  have hLT : ∀ q ∈ domain, L q ∈ T → L q ∈ a j '' domain := fun q hq h => by
    obtain ⟨r, hr, u, hu, he⟩ := hLbox q hq
    rw [he] at h ⊢
    exact hbox r hr u hu h
  have hmaps : MapsTo (endFlip false) domain domain := fun q hq => endFlip_mem hq
  have hu : UniqueDiffOn ℝ domain :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hp' := hp.update_endGerm j e (B := endGerm L false)
    (by
      rw [endGerm_eq_comp_endFlip]
      exact hLs.1.comp (contDiff_endFlip false).contMDiff.contMDiffOn hmaps)
    (fun q hq => by
      rw [endGerm_eq_comp_endFlip]
      exact KRel.injective_mfderivWithin_comp_of_within hLs.1 hu hmaps hq
        (((contDiff_endFlip false).differentiable (by simp)) q).differentiableWithinAt
        (injective_fderivWithin_endFlip false (hu q hq)) (hLs.2 _ (hmaps hq)))
    (fun q hq q' hq' h => by
      rw [endGerm_apply, endGerm_apply] at h
      rw [← endFlip_endFlip false q, injOn_lowArch _ hk hδ (hmaps hq) (hmaps hq') h,
        endFlip_endFlip])
    (fun q hq => ⟨mem_univ _, by
      rw [← endFlip_fst_eq_iff false, ← lowArch_mem_boundary_iff H.toBordismB hδ (hmaps hq),
        endGerm_apply, regionBoundary, frontier_univ, empty_union, univ_inter]⟩)
    (fun t ht => by
      rw [(hj t ht).1, (hj t ht).2, endGerm_false, endGerm_false, hL, (lowArch_ends _ hk _).1,
        (lowArch_ends _ hk _).2, neg_neg]
      exact ⟨rfl, rfl⟩)
    (fun l s t ht q hq h => by
      obtain ⟨q', hq', h'⟩ := hLT _ (hmaps hq) (by
        rw [← endGerm_apply L, ← h, hTp]
        exact Or.inl ⟨l, s, t, ht, rfl⟩)
      exact hp.2.2.2.2.2.1 l j s t ht q' hq' (by rw [h', ← endGerm_apply L, h]))
    (fun j' hj' q' hq' q hq h => by
      obtain ⟨q₁, hq₁, h'⟩ := hLT _ (hmaps hq) (by
        rw [← endGerm_apply L, ← h, hTp]
        exact Or.inr ⟨j', q'.1, q'.2, hq'.1.1, hq'.1.2, abs_le.2 hq'.2, rfl⟩)
      exact hj' (hp.2.2.2.2.1 j' j q' hq' q₁ hq₁ (by rw [h', ← endGerm_apply L, h])).1)
  set f := endGerm (endGerm L false) e with hf
  have hfL : f '' domain = L '' domain := by rw [hf, image_endGerm, image_endGerm]
  have hfL0 : f '' (Icc 0 1 ×ˢ {0}) = L '' (Icc 0 1 ×ˢ {0}) := by
    have h1 : ∀ (g : ℝ × ℝ → H.toBordismB.carrier) (e : Bool),
        endGerm g e '' (Icc 0 1 ×ˢ {0}) ⊆ g '' (Icc 0 1 ×ˢ {0}) := by
      rintro g e _ ⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩
      cases e
      · exact ⟨(s, 0), ⟨hs, rfl⟩, by rw [endGerm_false, neg_zero]⟩
      · exact ⟨(1 - s, 0), ⟨⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, rfl⟩, rfl⟩
    have h2 := h1 (endGerm L false) false
    have h3 := h1 f e
    rw [endGerm_endGerm] at h2
    rw [hf, endGerm_endGerm] at h3
    exact Subset.antisymm ((h1 _ _).trans (h1 _ _)) (h2.trans h3)
  have hT'eq : bandSet b ∪ arcSet (update a j f) = (T \ a j '' domain) ∪ L '' domain := by
    rw [← bandLines_Icc, bandLines_update hp j f Subset.rfl, bandLines_Icc, ← hTp, hfL]
  have hT' : P.IsTangle H.toBordismB.outCollar (bandSet b ∪ arcSet (update a j f)) := by
    refine .of_outCollar ⟨n, m, b, _, hp', rfl⟩ (show 0 < δ / 12 by positivity) fun q hq => ?_
    have hq0 := halfLineCoord_nonneg q.1
    have h1 := hcoll (halfLineCoord q.1) ⟨hq0, by linarith⟩ q.2
    rw [halfLineMk_coord] at h1
    rw [hT'eq]
    have h2 := outCollar_mem_lowArch_iff H.toBordismB hk hδ hq
    constructor
    · rintro (h | h)
      · exact h1.1.1 h.1
      · obtain ⟨t, ht, h | h⟩ := h2.1 h
        · obtain ⟨l, hl⟩ := FurtherNotions.PointAction.exists_cable_eq P i k
          exact ⟨l, t, ht, (hl t).trans h⟩
        · obtain ⟨l, hl⟩ := FurtherNotions.PointAction.exists_cable_eq P i k'
          exact ⟨l, t, ht, (hl t).trans h⟩
    · intro h
      by_cases hA : H.toBordismB.outCollar q ∈ a j '' domain
      · exact Or.inr (h2.2 (h1.2.1 hA))
      · exact Or.inl ⟨h1.1.2 h, hA⟩
  refine ⟨_, bandLines b (update a j f) {0}, hT',
    ⟨hT'.isRelLink, n, m, b, _, hp', rfl, bandLines_zero _ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ h
    exact h.2 (hLT q hq h.1)
  · rw [hT'eq]
    exact union_subset_union_left _ sdiff_subset
  · rw [bandLines_update hp j f (by simp), hfL0]
  -- the arch is the part of the tangle over the two strands
  have hR : (bandSet b ∪ arcSet (update a j f)) ∩
      (fun q : ℝ × ℝ => H.toBordismB.outCollar (halfLineMk q.1, P.interval i q.2)) ''
        (Icc 0 δ ×ˢ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1)) = L '' domain := by
    rw [hT'eq]
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, ?_⟩
    · rintro x ⟨⟨hx, hxA⟩ | hx, ⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      exacts [(hxA (hbox r hr u hu hx)).elim, hx]
    · obtain ⟨q, hq, rfl⟩ := hx
      obtain ⟨r, hr, u, hu, h⟩ := hLbox q hq
      exact ⟨(r, u), ⟨hr, hu⟩, h.symm⟩
  obtain ⟨R, hRc, hRd, hRT⟩ := hp'.exists_isClosed_rest j
  rw [update_self, hfL] at hRd hRT
  refine ⟨i, k, k', δ, hk, hδ, (congrArg IsConnected hR).mpr ?_, Rᶜ, hRc.isOpen_compl,
    Eq.trans ?_ hR.symm⟩
  · exact ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      hLs.1.continuousOn
  · refine Subset.antisymm (fun x hx => (hRT hx.1).resolve_right hx.2) fun x hx => ⟨?_, fun h => ?_⟩
    · exact hT'eq.superset (Or.inr hx)
    · exact disjoint_left.1 hRd hx h

end FurtherTheorems.GraphLikeBasis
