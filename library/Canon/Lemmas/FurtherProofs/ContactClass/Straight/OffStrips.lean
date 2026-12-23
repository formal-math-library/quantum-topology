/-
A page stays connected when parts of its strips are taken out.
-/
import Canon.Lemmas.FloerAnalysis.Contact.PageRegion

/-!
# Parts of strips taken out of a page

A page that stays connected when it is cut along the middles of disjoint strips also stays connected
when other parts of the strips are taken out, from each of whose complements one reaches a side of
the strip along a vertical segment.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_off_strips`: the page without the strips.
* `FurtherProofs.ContactClass.isPreconnected_sdiff_strips`: the page without parts of the strips.
-/

open Set Function FloerAnalysis.Contact

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [T2Space S] {ι : Type*} [Finite ι] {G : ι → ℂ → S}
  {P : Set S}

/-- The page without the strips is connected when the middles do not disconnect the page. -/
theorem isPreconnected_off_strips (hc : ∀ i, ContinuousOn (G i) closedStrip)
    (hi : ∀ i, InjOn (G i) closedStrip)
    (hdisj : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip))
    (hopen : ∀ i, IsOpen (G i '' openStrip))
    (hP : ∀ i, ∀ z ∈ closedStrip, G i z ∈ P ↔ z.re ∈ Ioo (0 : ℝ) 1)
    (hconn : IsPreconnected (P \ ⋃ i, G i '' midLine)) :
    IsPreconnected (P \ ⋃ i, G i '' openStrip) := by
  classical
  set D := P \ ⋃ i, G i '' midLine with hD
  -- the strips are pushed to their sides
  let q : ℂ → ℂ := fun z => ⟨z.re, if 0 < z.im then 1 else -1⟩
  have hq : ContinuousOn q {z | z.im ≠ 0} := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
    · refine ContinuousAt.congr (f := fun w : ℂ => (w.re : ℂ) - Complex.I) (by fun_prop) ?_
      filter_upwards [Complex.continuous_im.continuousAt.eventually_mem (isOpen_Iio.mem_nhds h)]
        with w hw
      apply Complex.ext <;> simp [q, (mem_Iio.1 hw).not_gt]
    · refine ContinuousAt.congr (f := fun w : ℂ => (w.re : ℂ) + Complex.I) (by fun_prop) ?_
      filter_upwards [Complex.continuous_im.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds h)]
        with w hw
      apply Complex.ext <;> simp [q, mem_Ioi.1 hw]
  have hqs : ∀ z ∈ closedStrip, q z ∈ closedStrip ∧ q z ∉ openStrip := fun z hz => by
    refine ⟨⟨hz.1, ?_⟩, fun h => ?_⟩
    · simp only [q, mem_preimage]
      split_ifs <;> norm_num
    · have := h.2
      simp only [q, mem_preimage] at this
      split_ifs at this <;> norm_num at this
  set R : S → S := fun x => if h : ∃ i, x ∈ G i '' closedStrip then
    G h.choose (q (invFunOn (G h.choose) closedStrip x)) else x with hR
  have huniq : ∀ {i j z w}, z ∈ closedStrip → w ∈ closedStrip → G i z = G j w → i = j ∧ z = w := by
    intro i j z w hz hw he
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨z, hz, he⟩ ⟨w, hw, rfl⟩
    exact ⟨rfl, hi i hz hw he⟩
  have hRG : ∀ i, ∀ z ∈ closedStrip, R (G i z) = G i (q z) := by
    intro i z hz
    have h : ∃ j, G i z ∈ G j '' closedStrip := ⟨i, z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := h.choose_spec
    simp only [hR, dif_pos h]
    rw [(huniq hw hz hwz).1, (hi i).leftInvOn_invFunOn hz]
  have hRout : ∀ x, (∀ i, x ∉ G i '' closedStrip) → R x = x := fun x hx => by
    simp only [hR, dif_neg (not_exists.2 hx)]
  have hDG : ∀ i, ∀ z ∈ closedStrip, G i z ∈ D → z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ≠ 0 :=
    fun i z hz hzD => ⟨(hP i z hz).1 hzD.1, fun h => hzD.2 (mem_iUnion.2 ⟨i, z, ⟨hz, h⟩, rfl⟩)⟩
  have hside : ∀ z ∈ closedStrip, z.re ∈ Ioo (0 : ℝ) 1 → z ∉ openStrip → q z = z := by
    intro z hz hre hzo
    have h1 : z.im = 1 ∨ z.im = -1 := by
      by_contra! hne
      exact hzo ⟨hre, lt_of_le_of_ne hz.2.1 (Ne.symm hne.2), lt_of_le_of_ne hz.2.2 hne.1⟩
    refine Complex.ext rfl ?_
    rcases h1 with h | h <;> simp [q, h]
  have hRc : ContinuousOn R D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let A : Option ι → Set D := fun o => Subtype.val ⁻¹'
      o.elim (⋃ i, G i '' openStrip)ᶜ fun i => G i '' closedStrip
    refine (locallyFinite_of_finite A).continuous (iUnion_eq_univ_iff.2 fun x => ?_) ?_ ?_
    · by_cases hx : ∃ i, (x : S) ∈ G i '' closedStrip
      · exact ⟨some hx.choose, hx.choose_spec⟩
      · refine ⟨none, fun hx' => hx ?_⟩
        obtain ⟨i, hi'⟩ := mem_iUnion.1 hx'
        exact ⟨i, image_mono openStrip_subset_closedStrip hi'⟩
    · rintro (_ | i)
      · exact (isOpen_iUnion hopen).isClosed_compl.preimage continuous_subtype_val
      · exact (isCompact_closedStrip.image_of_continuousOn (hc i)).isClosed.preimage
          continuous_subtype_val
    · rintro (_ | i)
      · refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
        simp only [domRestrict_apply]
        by_cases hx' : ∃ i, (x : S) ∈ G i '' closedStrip
        · obtain ⟨i, z, hz, hzx⟩ := hx'
          rw [← hzx, hRG i z hz, hside z hz (hDG i z hz (hzx.symm ▸ x.2)).1 fun hzo =>
            hx (mem_iUnion.2 ⟨i, z, hzo, hzx⟩)]
        · exact hRout x (not_exists.1 hx')
      · have h1 : ContinuousOn (fun x => G i (q (invFunOn (G i) closedStrip x)))
            (G i '' closedStrip ∩ D) := by
          refine (hc i).comp (hq.comp ((continuousOn_invFunOn (hc i) (hi i)).mono
            inter_subset_left) ?_) ?_
          · rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
            rw [(hi i).leftInvOn_invFunOn hz]
            exact (hDG i z hz hzD).2
          · rintro _ ⟨⟨z, hz, rfl⟩, hzD⟩
            change q _ ∈ _
            rw [(hi i).leftInvOn_invFunOn hz]
            exact (hqs z hz).1
        refine (h1.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩).congr ?_
        rintro ⟨_, hxD⟩ ⟨z, hz, rfl⟩
        simp only [domRestrict_apply, comp_apply]
        rw [hRG i z hz, (hi i).leftInvOn_invFunOn hz]
  convert hconn.image R hRc using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxD : x ∈ D := ⟨hx.1, fun h => hx.2 ?_⟩
    · refine ⟨x, hxD, ?_⟩
      by_cases hx' : ∃ i, x ∈ G i '' closedStrip
      · obtain ⟨i, z, hz, rfl⟩ := hx'
        rw [hRG i z hz, hside z hz (hDG i z hz hxD).1 fun hzo => hx.2 (mem_iUnion.2 ⟨i, z, hzo, rfl⟩)]
      · exact hRout x (not_exists.1 hx')
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, z, ⟨(hP i z hz.1).1 hx.1, by simp [hz.2]⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hx' : ∃ i, x ∈ G i '' closedStrip
    · obtain ⟨i, z, hz, rfl⟩ := hx'
      obtain ⟨hz1, hz2⟩ := hqs z hz
      rw [hRG i z hz]
      refine ⟨(hP i _ hz1).2 (hDG i z hz hx).1, fun h => ?_⟩
      obtain ⟨j, w, hw, hwz⟩ := mem_iUnion.1 h
      exact hz2 ((huniq (openStrip_subset_closedStrip hw) hz1 hwz).2 ▸ hw)
    · rw [hRout x (not_exists.1 hx')]
      refine ⟨hx.1, fun h => hx' ?_⟩
      obtain ⟨i, hi'⟩ := mem_iUnion.1 h
      exact ⟨i, image_mono openStrip_subset_closedStrip hi'⟩

/-- **Parts of strips taken out of a page.** -/
theorem isPreconnected_sdiff_strips (hc : ∀ i, ContinuousOn (G i) closedStrip)
    (hi : ∀ i, InjOn (G i) closedStrip)
    (hdisj : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip))
    (hopen : ∀ i, IsOpen (G i '' openStrip))
    (hP : ∀ i, ∀ z ∈ closedStrip, G i z ∈ P ↔ z.re ∈ Ioo (0 : ℝ) 1)
    (hconn : IsPreconnected (P \ ⋃ i, G i '' midLine)) {c : ι → Set ℂ} (hcs : ∀ i, c i ⊆ closedStrip)
    (hco : ∀ i, ∀ w ∈ c i, w.re ∈ Ioo (0 : ℝ) 1 → w ∈ openStrip)
    (hcv : ∀ i, ∀ w ∈ openStrip, w ∉ c i → (∀ t ∈ Icc w.im 1, (⟨w.re, t⟩ : ℂ) ∉ c i) ∨
      ∀ t ∈ Icc (-1) w.im, (⟨w.re, t⟩ : ℂ) ∉ c i) :
    IsPreconnected (P \ ⋃ i, G i '' c i) := by
  have hE := isPreconnected_off_strips hc hi hdisj hopen hP hconn
  set E := P \ ⋃ i, G i '' openStrip with hEdef
  set T := P \ ⋃ i, G i '' c i with hT
  have hmem : ∀ {i w}, w ∈ closedStrip → w.re ∈ Ioo (0 : ℝ) 1 → w ∉ c i → G i w ∈ T :=
    fun {i w} hw hre hwc => ⟨(hP i w hw).2 hre, fun h => by
      obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h
      obtain rfl : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ⟨z, hcs j hz, rfl⟩ ⟨w, hw, he.symm⟩
      exact hwc (hi j (hcs j hz) hw he ▸ hz)⟩
  have hET : E ⊆ T := fun x hx => ⟨hx.1, fun h => hx.2 (by
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, w, hco i w hw ((hP i w (hcs i hw)).1 hx.1), rfl⟩)⟩
  have hall : ∀ x ∈ T, ∃ A ⊆ T, IsPreconnected A ∧ x ∈ A ∧ (A ∩ E).Nonempty := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, hxE⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hxE ⟨hx.1, h⟩)
    have hwc : w ∉ c i := fun h => hx.2 (mem_iUnion.2 ⟨i, w, h, rfl⟩)
    have hv : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc (-1) 1 → w.im ∈ I →
        (∀ t ∈ I, (⟨w.re, t⟩ : ℂ) ∉ c i) → ∀ t₁ ∈ I, t₁ = 1 ∨ t₁ = -1 →
        ∃ A ⊆ T, IsPreconnected A ∧ G i w ∈ A ∧ (A ∩ E).Nonempty := by
      intro I hI hI1 hwI hIc t₁ ht₁ h1
      have hcont : Continuous fun t : ℝ => (⟨w.re, t⟩ : ℂ) := by
        have : (fun t : ℝ => (⟨w.re, t⟩ : ℂ)) = fun t : ℝ => (w.re : ℂ) + (t : ℂ) * Complex.I :=
          funext fun t => by apply Complex.ext <;> simp
        rw [this]
        fun_prop
      have hs : ∀ t ∈ I, (⟨w.re, t⟩ : ℂ) ∈ closedStrip := fun t ht =>
        ⟨Ioo_subset_Icc_self hw.1, hI1 ht⟩
      refine ⟨(fun t : ℝ => G i ⟨w.re, t⟩) '' I, ?_, hI.image _ ((hc i).comp hcont.continuousOn hs),
        ⟨_, hwI, rfl⟩, _, ⟨t₁, ht₁, rfl⟩, (hmem (hs t₁ ht₁) hw.1 (hIc t₁ ht₁)).1, fun h => ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact hmem (hs t ht) hw.1 (hIc t ht)
      · obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h
        obtain rfl : j = i := by
          by_contra hne
          exact Set.disjoint_left.1 (hdisj hne) ⟨z, openStrip_subset_closedStrip hz, rfl⟩
            ⟨_, hs t₁ ht₁, he.symm⟩
        rw [hi j (openStrip_subset_closedStrip hz) (hs t₁ ht₁) he] at hz
        have := hz.2
        rcases h1 with rfl | rfl <;> simp at this
    rcases hcv i w hw hwc with h | h
    · exact hv _ isPreconnected_Icc (Icc_subset_Icc_left hw.2.1.le) ⟨le_rfl, hw.2.2.le⟩ h 1
        ⟨hw.2.2.le, le_rfl⟩ (Or.inl rfl)
    · exact hv _ isPreconnected_Icc (Icc_subset_Icc_right hw.2.2.le) ⟨hw.2.1.le, le_rfl⟩ h (-1)
        ⟨le_rfl, hw.2.1.le⟩ (Or.inr rfl)
  rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact isPreconnected_empty
  obtain ⟨-, -, -, -, p, -, hp⟩ := hall x hx
  refine isPreconnected_of_forall p fun y hy => ?_
  obtain ⟨A, hAT, hA, hyA, q, hqA, hqE⟩ := hall y hy
  exact ⟨A ∪ E, union_subset hAT hET, Or.inr hp, Or.inl hyA, hA.union q hqA hqE hE⟩

end FurtherProofs.ContactClass
