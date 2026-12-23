/-
Lemmas only: coordinates of a disc that continue given coordinates of a strip reaching its end.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# End coordinates

An open unit square is embedded in a space inside a subset homeomorphic to a disc, and the part
of it up to height three quarters is closed in that subset, so that it is a strip reaching the
end of the disc.  Then coordinates of the whole subset by the square agree with the given ones
up to that height.

The line at height three quarters goes to a Jordan curve under an inversion centred above it,
whose inside comes from the strip, and the Schoenflies theorem compares it with the straight
line of a model.

## Main results

* `FloerTheory.BorderedUniqueness.exists_endCoordinates`: the coordinates.
-/

open Set Filter Topology Metric Function PlaneCurve

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {i : ℝ × ℝ → ℂ}

/-- The strip up to height three quarters lies in the square. -/
private theorem strip_subset :
    Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  prod_mono Subset.rfl fun _ h => ⟨h.1, h.2.trans_lt (by norm_num)⟩

/-- A closed strip in the plane leaves every compact set towards its ends. -/
private theorem exists_margin (hi : ContinuousOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hinj : InjOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hF : IsClosed (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) {K : Set ℂ} (hK : IsCompact K) :
    ∃ δ > 0, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4), i q ∈ K → δ ≤ q.1 ∧ q.1 ≤ 1 - δ := by
  set S := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  set A := Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)
  have hcont : ContinuousOn (invFunOn i S) (i '' S) := by
    refine fun y hy V hV => ?_
    obtain ⟨p, hp, rfl⟩ := hy
    rw [hinj.leftInvOn_invFunOn hp] at hV
    obtain ⟨O, hOV, hO, hpO⟩ := _root_.mem_nhds_iff.1 hV
    have hopen : IsOpen (i '' (O ∩ S)) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [Complex.finrank_real_complex])
        (hO.inter (isOpen_Ioo.prod isOpen_Ioo)) (hi.mono inter_subset_right)
        (hinj.mono inter_subset_right)
    refine mem_map.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds (mem_image_of_mem i ⟨hpO, hp⟩))) ?_)
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hr.2]
    exact hOV hr.1
  have hc : IsCompact (invFunOn i S '' (i '' A ∩ K)) :=
    (hK.inter_left hF).image_of_continuousOn
      (hcont.mono (inter_subset_left.trans (image_mono strip_subset)))
  have hsub : Prod.fst '' (invFunOn i S '' (i '' A ∩ K)) ⊆ Ioo 0 1 := by
    rintro _ ⟨_, ⟨_, ⟨⟨q, hq, rfl⟩, -⟩, rfl⟩, rfl⟩
    rw [hinj.leftInvOn_invFunOn (strip_subset hq)]
    exact hq.1
  obtain ⟨δ, hδ, hδI⟩ := (hc.image continuous_fst).exists_cthickening_subset_open isOpen_Ioo hsub
  refine ⟨δ, hδ, fun q hq hqK => ?_⟩
  have hmem : q.1 ∈ Prod.fst '' (invFunOn i S '' (i '' A ∩ K)) :=
    ⟨q, ⟨i q, ⟨mem_image_of_mem i hq, hqK⟩, hinj.leftInvOn_invFunOn (strip_subset hq)⟩, rfl⟩
  have h1 := hδI (mem_cthickening_of_dist_le (q.1 - δ) q.1 δ _ hmem
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]))
  have h2 := hδI (mem_cthickening_of_dist_le (q.1 + δ) q.1 δ _ hmem
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]))
  exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

/-- The inversion centred above a closed strip turns its top line into a Jordan curve whose
inside is the image of the rest of the strip. -/
private theorem exists_curve (hi : ContinuousOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hinj : InjOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hF : IsClosed (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) :
    ∃ (z : ℂ) (γ : Circle → ℂ), z ∉ i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) ∧ Continuous γ ∧
      Injective γ ∧ γ 1 = z ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, γ (AddCircle.homeomorphCircle one_ne_zero (x : AddCircle (1 : ℝ))) =
        inversion z (i (x, 3 / 4))) ∧
      Jordan.inside (range γ) ∪ range γ =
        insert z (inversion z '' (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) := by
  set A := Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) with hA
  set z := i (1 / 2, 7 / 8) with hz
  have hzS : ((1 / 2 : ℝ), (7 / 8 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by norm_num
  have hzF : z ∉ i '' A := fun ⟨q, hq, he⟩ => by
    have := hq.2.2
    rw [hinj (strip_subset hq) hzS he] at this
    norm_num at this
  have hne : ∀ q ∈ A, i q ≠ z := fun q hq h => hzF (h ▸ mem_image_of_mem i hq)
  have hinv := inversion_involutive z
  set c : ℝ → ℂ := fun x => if x ∈ Ioo (0 : ℝ) 1 then inversion z (i (x, 3 / 4)) else z with hc
  have htop : ∀ x ∈ Ioo (0 : ℝ) 1, (x, (3 / 4 : ℝ)) ∈ A := fun x hx => ⟨hx, by norm_num⟩
  have hcne : ∀ x ∈ Ioo (0 : ℝ) 1, c x ≠ z := fun x hx h => by
    simp only [hc, if_pos hx] at h
    exact inversion_ne (hne _ (htop x hx)) h
  -- continuity up to the ends
  have hcc : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have h1 : ContinuousAt (fun y : ℝ => i (y, 3 / 4)) x :=
        ContinuousAt.comp (f := fun y : ℝ => (y, (3 / 4 : ℝ))) (g := i)
          (hi.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (strip_subset (htop x hx))))
          (Continuous.prodMk_left _).continuousAt
      refine (ContinuousAt.comp (g := inversion z) (f := fun y : ℝ => i (y, 3 / 4))
        ((continuousOn_inversion z).continuousAt (isOpen_compl_singleton.mem_nhds
          (hne _ (htop x hx)))) h1).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp only [hc, if_pos hy, comp_apply]
    · have hcx : c x = z := if_neg hx
      rw [ContinuousAt, hcx, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδi⟩ := exists_margin hi hinj hF (isCompact_closedBall z ε⁻¹)
      filter_upwards [ball_mem_nhds x hδ] with y hy
      by_cases hy' : y ∈ Ioo (0 : ℝ) 1
      swap
      · simp only [hc, if_neg hy', dist_self, hε]
      simp only [hc, if_pos hy', dist_eq_norm, norm_inversion_sub]
      rw [inv_lt_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 (hne _ (htop y hy')))) hε]
      by_contra h
      have := hδi _ (htop y hy') (by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h)
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      rcases le_or_gt x 0 with hx0 | hx0
      · linarith
      · have : 1 ≤ x := not_lt.1 fun h' => hx ⟨hx0, h'⟩
        linarith
  have hc0 : c 0 = z := if_neg fun h => lt_irrefl 0 h.1
  have hlift : ∀ x ∈ Ico (0 : ℝ) 1, AddCircle.liftIco 1 0 c (x : AddCircle (1 : ℝ)) = c x :=
    fun x hx => AddCircle.liftIco_zero_coe_apply hx
  set H := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero with hH
  set γ : Circle → ℂ := fun ζ => AddCircle.liftIco 1 0 c (H.symm ζ) with hγ
  have hγe : ∀ x ∈ Ico (0 : ℝ) 1, γ (H (x : AddCircle (1 : ℝ))) = c x := fun x hx => by
    simp only [hγ, H.symm_apply_apply]
    exact hlift x hx
  have hpre : ∀ ζ, ∃ x ∈ Ico (0 : ℝ) 1, H (x : AddCircle (1 : ℝ)) = ζ := fun ζ => by
    obtain ⟨x, hx, he⟩ : H.symm ζ ∈ (↑) '' Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      trivial
    exact ⟨x, by simpa using hx, by rw [he, H.apply_symm_apply]⟩
  have hγc : Continuous γ := (AddCircle.liftIco_zero_continuous
    (hc0.trans (if_neg fun h => lt_irrefl 1 h.2).symm) hcc.continuousOn).comp H.symm.continuous
  have hγi : Injective γ := by
    intro ζ η he
    obtain ⟨x, hx, rfl⟩ := hpre ζ
    obtain ⟨y, hy, rfl⟩ := hpre η
    rw [hγe x hx, hγe y hy] at he
    rcases hx.1.eq_or_lt with rfl | hx0 <;> rcases hy.1.eq_or_lt with rfl | hy0
    · rfl
    · exact absurd (he.symm.trans hc0) (hcne y ⟨hy0, hy.2⟩)
    · exact absurd (he.trans hc0) (hcne x ⟨hx0, hx.2⟩)
    · simp only [hc, if_pos (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx.2⟩),
        if_pos (show y ∈ Ioo (0 : ℝ) 1 from ⟨hy0, hy.2⟩)] at he
      have hxy : x = y := (Prod.ext_iff.1 (hinj (strip_subset (htop x ⟨hx0, hx.2⟩))
        (strip_subset (htop y ⟨hy0, hy.2⟩)) (hinv.injective he))).1
      rw [hxy]
  have hγ1 : γ 1 = z := by
    have h0 : H ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
      rw [hH, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, mul_zero,
        Circle.exp_zero]
    rw [← h0, hγe 0 ⟨le_rfl, one_pos⟩, hc0]
  refine ⟨z, γ, hzF, hγc, hγi, hγ1,
    fun x hx => (hγe x (Ioo_subset_Ico_self hx)).trans (if_pos hx), ?_⟩
  -- the inside
  have hrange : ∀ w, w ∈ range γ ↔ w = z ∨ ∃ x ∈ Ioo (0 : ℝ) 1, inversion z (i (x, 3 / 4)) = w := by
    intro w
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hpre ζ
      rw [hγe x hx]
      rcases hx.1.eq_or_lt with rfl | hx0
      · exact Or.inl hc0
      · exact Or.inr ⟨x, ⟨hx0, hx.2⟩, (if_pos (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx.2⟩)).symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨1, hγ1⟩
      · exact ⟨_, (hγe x (Ioo_subset_Ico_self hx)).trans (if_pos hx)⟩
  set A' := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (3 / 4)
  set U := inversion z '' (i '' A') with hU
  set Kc := insert z (inversion z '' (i '' A)) with hKc
  have hA'A : A' ⊆ A := prod_mono Subset.rfl Ioo_subset_Ioc_self
  have hKU : Kc = U ∪ range γ := by
    ext w
    rw [mem_union, hrange]
    constructor
    · rintro (h | ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inl h)
      rcases ht.2.eq_or_lt with h | h
      · exact Or.inr (Or.inr ⟨x, hx, by rw [show t = 3 / 4 from h]⟩)
      · exact Or.inl (mem_image_of_mem _ (mem_image_of_mem i ⟨hx, ht.1, h⟩))
    · rintro (h | h | ⟨x, hx, rfl⟩)
      · exact Or.inr (image_mono (image_mono hA'A) h)
      · exact Or.inl h
      · exact Or.inr (mem_image_of_mem _ (mem_image_of_mem i (htop x hx)))
  have hUγ : Disjoint U (range γ) := by
    refine disjoint_left.2 fun w hw hwγ => ?_
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hw
    rcases (hrange _).1 hwγ with h | ⟨x, hx, h⟩
    · exact inversion_ne (hne q (hA'A hq)) h
    · exact hq.2.2.ne (Prod.ext_iff.1 (hinj (strip_subset (htop x hx)) (strip_subset (hA'A hq))
        (hinv.injective h))).2.symm
  have hA'o : IsOpen (i '' A') := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Complex.finrank_real_complex]) (isOpen_Ioo.prod isOpen_Ioo)
    (hi.mono (hA'A.trans strip_subset)) (hinj.mono (hA'A.trans strip_subset))
  have hUo : IsOpen U := isOpen_image_inversion hA'o fun h => hzF (image_mono hA'A h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl z hzF
  have hKcc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ⟨?_⟩ ?_
    · have he : Kcᶜ = inversion z '' ((i '' A)ᶜ \ {z}) := by
        rw [image_inversion]
        ext w
        simp only [hKc, image_inversion, mem_compl_iff, mem_insert_iff, mem_preimage,
          Set.mem_sdiff, mem_singleton_iff, not_or]
        rw [and_comm, and_congr_right_iff]
        exact fun _ => not_congr ⟨fun h => by rw [h, inversion_self],
          fun h => by rw [← hinv w, h, inversion_self]⟩
      rw [he]
      exact isOpen_image_inversion (hF.isOpen_compl.sdiff isClosed_singleton) fun h => h.2 rfl
    · refine (isBounded_closedBall (x := z) (r := r⁻¹)).subset ?_
      rintro w (rfl | ⟨u, hu, rfl⟩)
      · exact mem_closedBall_self (inv_pos.2 hr).le
      · rw [mem_closedBall, dist_eq_norm, norm_inversion_sub]
        refine inv_anti₀ hr (not_lt.1 fun h => ?_)
        exact hball (by rwa [mem_ball, dist_eq_norm]) hu
  have hUin : U ⊆ Jordan.inside (range γ) := by
    intro w hw
    refine ⟨disjoint_left.1 hUγ hw, (hKcc.isBounded.subset (hKU ▸ subset_union_left)).subset ?_⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo
      hKcc.isClosed.isOpen_compl (disjoint_left.2 fun u hu hu' => hu' (hKU ▸ Or.inl hu))
      (fun u hu => (em (u ∈ Kc)).imp (fun h => ((hKU ▸ h : u ∈ U ∪ range γ)).resolve_right
        (connectedComponentIn_subset _ _ hu)) id)
      ⟨w, mem_connectedComponentIn (disjoint_left.1 hUγ hw), hw⟩
  have hne' : U.Nonempty := ((Nonempty.prod (nonempty_Ioo.2 one_pos)
    (nonempty_Ioo.2 (by norm_num))).image i).image _
  have hinU : Jordan.inside (range γ) ⊆ U :=
    (Jordan.isConnected_inside_range hγc hγi).isPreconnected.subset_left_of_subset_union hUo
      hKcc.isClosed.isOpen_compl (disjoint_left.2 fun u hu hu' => hu' (hKU ▸ Or.inl hu))
      (fun u hu => (em (u ∈ Kc)).imp (fun h => ((hKU ▸ h : u ∈ U ∪ range γ)).resolve_right
        hu.1) id)
      (hne'.mono fun u hu => ⟨hUin hu, hu⟩)
  rw [hKU, Subset.antisymm hUin hinU]

/-- A closed strip in the plane is carried to another one, along the top lines, by a bijection
of the plane that is continuous. -/
private theorem exists_stripShift {i₀ : ℝ × ℝ → ℂ}
    (hi₀ : ContinuousOn i₀ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hinj₀ : InjOn i₀ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hF₀ : IsClosed (i₀ '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)))
    (hi : ContinuousOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hinj : InjOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hF : IsClosed (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) :
    ∃ T : ℂ → ℂ, Continuous T ∧ Bijective T ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, T (i₀ (x, 3 / 4)) = i (x, 3 / 4)) ∧
      ∀ w, T w ∈ i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) ↔
        w ∈ i₀ '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) := by
  obtain ⟨z₀, γ₀, hz₀, hγ₀c, hγ₀i, hγ₀1, hγ₀, hin₀⟩ := exists_curve hi₀ hinj₀ hF₀
  obtain ⟨z, γ, hz, hγc, hγi, hγ1, hγ, hin⟩ := exists_curve hi hinj hF
  have hext : ∀ ζ, Function.extend γ₀ γ 0 (γ₀ ζ) = γ ζ := hγ₀i.extend_apply γ 0
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane (J := range γ₀) (J' := range γ)
    (h₀ := Function.extend γ₀ γ 0) ⟨γ₀, hγ₀c, hγ₀i, rfl⟩ ⟨γ, hγc, hγi, rfl⟩
    (by
      rw [continuousOn_iff_continuous_domRestrict,
        ← (hγ₀c.isClosedEmbedding hγ₀i).isEmbedding.toHomeomorph.comp_continuous_iff']
      refine hγc.congr fun ζ => ?_
      exact (hext ζ).symm)
    (by
      rintro _ ⟨ζ, rfl⟩ _ ⟨η, rfl⟩ h
      rw [hext, hext] at h
      rw [hγi h])
    (by rw [← range_comp]; exact congrArg range (funext hext))
  have hGγ : ∀ ζ, G (γ₀ ζ) = γ ζ := fun ζ => (hG (mem_range_self ζ)).trans (hext ζ)
  have hGz : G z₀ = z := by rw [← hγ₀1, hGγ, hγ1]
  have hKc : ∀ u, G u ∈ insert z (inversion z '' (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) ↔
      u ∈ insert z₀ (inversion z₀ '' (i₀ '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) := by
    have hGr : range γ = G '' range γ₀ := by rw [← range_comp]; exact congrArg range (funext fun
      ζ => (hGγ ζ).symm)
    intro u
    rw [← hin₀, ← hin, hGr, Jordan.inside_image, ← image_union, G.injective.mem_set_image]
  refine ⟨fun w => inversion z (G (inversion z₀ w)), ?_,
    (inversion_involutive z).bijective.comp (G.bijective.comp (inversion_involutive z₀).bijective),
    fun x hx => ?_, fun w => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = z₀
    · subst hw
      rw [ContinuousAt]
      simp only [inversion_self, hGz, Metric.tendsto_nhds]
      intro ε hε
      have hK : IsCompact (G.symm '' closedBall z ε⁻¹) :=
        (isCompact_closedBall z ε⁻¹).image G.symm.continuous
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall w
      filter_upwards [ball_mem_nhds w (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max R 1))]
        with v hv
      rcases eq_or_ne v w with rfl | hvw
      · simp [inversion_self, hGz, hε]
      have hne : G (inversion w v) ≠ z := fun h =>
        inversion_ne hvw (G.injective (h.trans hGz.symm))
      rw [dist_eq_norm, norm_inversion_sub, inv_lt_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hne)) hε]
      by_contra h
      have := hR ⟨G (inversion w v), by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 h,
        G.symm_apply_apply _⟩
      rw [mem_closedBall, dist_eq_norm, norm_inversion_sub] at this
      rw [mem_ball, dist_eq_norm, lt_inv_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hvw))
        (lt_max_of_lt_right one_pos)] at hv
      linarith [le_max_left R 1]
    · have h1 : G (inversion z₀ w) ≠ z := fun h =>
        inversion_ne hw (G.injective (h.trans hGz.symm))
      have h2 : ContinuousAt (fun v => G (inversion z₀ v)) w :=
        ContinuousAt.comp (g := G) (f := inversion z₀) G.continuous.continuousAt
          ((continuousOn_inversion z₀).continuousAt (isOpen_compl_singleton.mem_nhds hw))
      exact ContinuousAt.comp (g := inversion z) (f := fun v => G (inversion z₀ v))
        ((continuousOn_inversion z).continuousAt (isOpen_compl_singleton.mem_nhds h1)) h2
  · show inversion z (G (inversion z₀ (i₀ (x, 3 / 4)))) = _
    rw [← hγ₀ x hx, hGγ, hγ x hx, inversion_involutive z]
  · rcases eq_or_ne w z₀ with rfl | hw
    · simp only [inversion_self, hGz]
      exact iff_of_false hz hz₀
    · have h1 : G (inversion z₀ w) ≠ z := fun h =>
        inversion_ne hw (G.injective (h.trans hGz.symm))
      have key := hKc (inversion z₀ w)
      rw [mem_insert_iff, mem_insert_iff, or_iff_right h1, or_iff_right (inversion_ne hw),
        image_inversion, image_inversion, mem_preimage, mem_preimage,
        inversion_involutive z₀ w] at key
      exact key

/-- The square as the plane. -/
private def squareChart (q : ℝ × ℝ) : ℂ :=
  ⟨Real.tan (Real.pi * (q.1 - 1 / 2)), Real.tan (Real.pi * (q.2 - 1 / 2))⟩

private theorem angle_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.pi * (x - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩

private theorem exists_angle (a : ℝ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, Real.tan (Real.pi * (x - 1 / 2)) = a := by
  refine ⟨Real.arctan a / Real.pi + 1 / 2, ⟨?_, ?_⟩, ?_⟩
  · have := Real.neg_pi_div_two_lt_arctan a
    field_simp
    linarith
  · have := Real.arctan_lt_pi_div_two a
    field_simp
    linarith
  · rw [add_sub_cancel_right, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan]

private theorem continuousOn_squareChart :
    ContinuousOn squareChart (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have h : ∀ {f : ℝ × ℝ → ℝ}, Continuous f →
      (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f q ∈ Ioo (0 : ℝ) 1) →
      ContinuousOn (fun q => Real.tan (Real.pi * (f q - 1 / 2)))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := fun hf hm =>
    Real.continuousOn_tan_Ioo.comp (by fun_prop : Continuous _).continuousOn
      fun q hq => angle_mem (hm q hq)
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((h continuous_fst fun q hq => hq.1).prodMk (h continuous_snd fun q hq => hq.2))

private theorem injOn_squareChart : InjOn squareChart (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro p hp q hq h
  have h1 := Real.injOn_tan (angle_mem hp.1) (angle_mem hq.1) (congrArg Complex.re h :)
  have h2 := Real.injOn_tan (angle_mem hp.2) (angle_mem hq.2) (congrArg Complex.im h :)
  simp only [mul_eq_mul_left_iff, Real.pi_ne_zero, or_false, sub_left_inj] at h1 h2
  exact Prod.ext h1 h2

private theorem image_squareChart_strip :
    squareChart '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) = {w : ℂ | w.im ≤ 1} := by
  have h34 : Real.tan (Real.pi * (3 / 4 - 1 / 2)) = 1 := by
    rw [show Real.pi * (3 / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have hm : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    show Real.tan _ ≤ 1
    refine le_of_le_of_eq ?_ h34
    refine Real.strictMonoOn_tan.monotoneOn (angle_mem (strip_subset hq).2) (angle_mem hm) ?_
    nlinarith [Real.pi_pos, hq.2.2]
  · intro hw
    obtain ⟨x, hx, hx'⟩ := exists_angle w.re
    obtain ⟨t, ht, ht'⟩ := exists_angle w.im
    refine ⟨(x, t), ⟨hx, ht.1, not_lt.1 fun h => ?_⟩, Complex.ext hx' ht'⟩
    have := Real.strictMonoOn_tan (angle_mem hm) (angle_mem ht)
      (by nlinarith [Real.pi_pos] : Real.pi * (3 / 4 - 1 / 2) < Real.pi * (t - 1 / 2))
    rw [h34, ht'] at this
    exact absurd hw (not_le.2 this)

/-- A closed strip in the plane extends to coordinates of the plane. -/
private theorem exists_planeCoordinates (hi : ContinuousOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hinj : InjOn i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hF : IsClosed (i '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4))) :
    ∃ f : ℝ × ℝ → ℂ, ContinuousOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      InjOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      f '' Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 = univ ∧
      EqOn f i (Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) := by
  obtain ⟨T, hTc, hTb, htop, hTF⟩ := exists_stripShift continuousOn_squareChart injOn_squareChart
    (by rw [image_squareChart_strip]; exact isClosed_le Complex.continuous_im continuous_const)
    hi hinj hF
  set A := Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) with hA
  set f : ℝ × ℝ → ℂ := fun q => if q.2 ≤ 3 / 4 then i q else T (squareChart q) with hf
  have hhigh : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ¬q.2 ≤ 3 / 4 → f q ∉ i '' A := by
    intro q hq h hmem
    simp only [hf, if_neg h] at hmem
    obtain ⟨p, hp, he⟩ := (hTF _).1 hmem
    exact h (injOn_squareChart (strip_subset hp) hq he ▸ hp.2.2)
  refine ⟨f, ?_, ?_, ?_, fun q hq => if_pos hq.2.2⟩
  · refine ContinuousOn.if ?_ (hi.mono inter_subset_left)
      ((hTc.comp_continuousOn continuousOn_squareChart).mono inter_subset_left)
    rintro ⟨x, t⟩ ⟨hq, hfr⟩
    obtain rfl : t = 3 / 4 := frontier_le_subset_eq continuous_snd continuous_const hfr
    exact (htop x hq.1).symm
  · intro p hp q hq h
    by_cases h1 : p.2 ≤ 3 / 4 <;> by_cases h2 : q.2 ≤ 3 / 4
    · simp only [hf, if_pos h1, if_pos h2] at h
      exact hinj hp hq h
    · exact absurd (h ▸ ⟨p, ⟨hp.1, hp.2.1, h1⟩, (if_pos h1).symm⟩ : f q ∈ i '' A) (hhigh q hq h2)
    · exact absurd (h.symm ▸ ⟨q, ⟨hq.1, hq.2.1, h2⟩, (if_pos h2).symm⟩ : f p ∈ i '' A)
        (hhigh p hp h1)
    · simp only [hf, if_neg h1, if_neg h2] at h
      exact injOn_squareChart hp hq (hTb.injective h)
  · refine eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ i '' A
    · obtain ⟨q, hq, rfl⟩ := hw
      exact ⟨q, strip_subset hq, if_pos hq.2.2⟩
    obtain ⟨u, rfl⟩ := hTb.surjective w
    obtain ⟨x, hx, hx'⟩ := exists_angle u.re
    obtain ⟨t, ht, ht'⟩ := exists_angle u.im
    have hu : squareChart (x, t) = u := Complex.ext hx' ht'
    have h : ¬t ≤ 3 / 4 := fun h => hw ((hTF u).2 ⟨(x, t), ⟨hx, ht.1, h⟩, hu⟩)
    exact ⟨(x, t), ⟨hx, ht⟩, (if_neg h).trans (congrArg T hu)⟩

/-- **End coordinates.**  Coordinates of a square in a disc whose part up to height three
quarters is closed in the disc extend from there to coordinates of the whole disc. -/
theorem exists_endCoordinates {X : Type*} [TopologicalSpace X] {E : Set X}
    (φ : E ≃ₜ ball (0 : ℂ) 1) {j : ℝ × ℝ → X}
    (hjc : ContinuousOn j (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hji : InjOn j (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hjE : MapsTo j (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) E)
    (hcl : closure (j '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) ∩ E ⊆
      j '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) :
    ∃ h : ℝ × ℝ → X, ContinuousOn h (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      InjOn h (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      h '' Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 = E ∧
      EqOn h j (Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) := by
  classical
  set S := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 with hS
  set A := Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) with hA
  set ψ : E ≃ₜ ℂ := φ.trans Homeomorph.unitBall.symm
  set i : ℝ × ℝ → ℂ := fun q => if h : q ∈ S then ψ ⟨j q, hjE h⟩ else 0 with hi
  have hiS : ∀ {q} (h : q ∈ S), i q = ψ ⟨j q, hjE h⟩ := fun h => dif_pos h
  have hic : ContinuousOn i S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun q : S => ψ ⟨j q, hjE q.2⟩ := ψ.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hjc).subtype_mk _)
    exact h1.congr fun q => (hiS q.2).symm
  have hiinj : InjOn i S := fun p hp q hq h => by
    rw [hiS hp, hiS hq] at h
    exact hji hp hq (Subtype.ext_iff.1 (ψ.injective h))
  have himg : i '' A = ψ '' (Subtype.val ⁻¹' (j '' A)) := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, mem_image_of_mem j hq, (hiS (strip_subset hq)).symm⟩
    · rintro ⟨⟨y, hy⟩, ⟨q, hq, he⟩, rfl⟩
      exact ⟨q, hq, (hiS (strip_subset hq)).trans (congrArg ψ (Subtype.ext he))⟩
  have hF : IsClosed (i '' A) := by
    rw [himg, ψ.isClosed_image, ← closure_subset_iff_isClosed]
    intro y hy
    exact hcl ⟨(continuous_subtype_val.closure_preimage_subset _) hy, y.2⟩
  obtain ⟨f, hfc, hfi, hfu, hfe⟩ := exists_planeCoordinates hic hiinj hF
  refine ⟨fun q => ψ.symm (f q), ?_, fun p hp q hq h => ?_, ?_, fun q hq => ?_⟩
  · exact continuous_subtype_val.comp_continuousOn (ψ.symm.continuous.comp_continuousOn hfc)
  · exact hfi hp hq (ψ.symm.injective (Subtype.ext h))
  · rw [← image_image (fun w => ((ψ.symm w : E) : X)) f, hfu, image_univ]
    exact (ψ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · show ((ψ.symm (f q) : E) : X) = j q
    rw [hfe hq, hiS (strip_subset hq), ψ.symm_apply_apply]

end FloerTheory.BorderedUniqueness
