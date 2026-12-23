/-
A strand of a framed link slides off a box over a band that runs through the box.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Components
import Canon.Lemmas.FurtherNotions.KirbySlide.FlapLink
import Canon.Lemmas.FurtherNotions.KirbySlide.LocalSlide
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves
import Canon.Lemmas.Skein.BallExistence

/-!
# A strand slides off a box

A band `k` runs once through a box in a 3-manifold, and the other components of a framed link run
straight through the box at finitely many places.  The strand next to the band slides over it, and
then it does not meet a thinner slice of the box any more.

## Main results

* `FurtherNotions.KirbySlide.exists_strandSlide`: the slide of a strand.
-/

open Set Function Metric Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-! ### The old and the new place of the strand -/

/-- The old place of the strand lies below the ring. -/
theorem two_lt_norm_of_abs_im_add_le {z : ℂ} (hz : |z.im + 4| ≤ 1 / 2) : 2 < ‖z‖ := by
  linarith [(abs_le.1 hz).2, neg_im_le_norm z]

/-- The new place of the strand does not meet the sector below the ring. -/
theorem neg_im_div_two_lt_of_lift {z : ℂ} (hz : |z.im + 4 - lift z.re| ≤ 1 / 2) :
    -z.im / 2 < |z.re| ∧ 2 < ‖z‖ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  obtain h3 | h3 := le_or_gt |z.re| 3
  · rw [lift_of_abs_le h3] at h1 h2
    exact ⟨by linarith [abs_nonneg z.re], by linarith [Complex.abs_im_le_norm z, le_abs_self z.im]⟩
  · have h4 := lift_nonneg z.re
    exact ⟨by linarith, by linarith [Complex.abs_re_le_norm z]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {q : (ℝ × ℝ) × ℝ → M} {J : Set ℝ}
  {r h d w c : ℝ} {k : ℝ × ℝ → M}

/-- **A strand slides off a box.**  The strand over `b`, next to the band `k`, slides over the band;
afterwards it misses a thinner slice of the box. -/
theorem exists_strandSlide (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    {C : FramedLink (𝓡 3) M} {D : Finset ℝ} (hDJ : ↑D ⊆ J) {b ε : ℝ} (hb : b ∈ D) (hdb : d ≠ b)
    (hD : ∀ x ∈ D, x ∈ uIcc d b → x = b) (hε : 0 < ε) (hεr : ε < r)
    (hC : ∀ p ∈ box J r h, q p ∈ (C : Set M) ↔ p.1.1 ∈ D ∧ |p.1.2| ≤ ε)
    (hCk : Disjoint (C : Set M) (bandSet fun _ : Fin 1 => k)) {L : FramedLink (𝓡 3) M}
    (hL : (L : Set M) = (C : Set M) ∪ bandSet fun _ : Fin 1 => k) :
    ∃ C' L' : FramedLink (𝓡 3) M, IsLinkEquivalent L L' ∧
      (L' : Set M) = (C' : Set M) ∪ bandSet (thinBand (1 / 4) fun _ : Fin 1 => k) ∧
      Disjoint (C' : Set M) (bandSet (thinBand (1 / 4) fun _ : Fin 1 => k)) ∧
      (∀ p ∈ box J r (h / 16), q p ∈ (C' : Set M) ↔ p.1.1 ∈ D.erase b ∧ |p.1.2| ≤ ε) ∧
      ∀ x, x ∉ q '' box J r h → x ∉ bandSet (fun _ : Fin 1 => k) →
        (x ∈ (C' : Set M) ↔ x ∈ (C : Set M)) := by
  have := C.isManifold
  have := C.t2Space
  obtain ⟨γ, τ, hγ, hγD⟩ := exists_reach hb hdb hD hk.width_pos hk.width_lt hε hεr
  replace hγ := hγ.mono (hq.ordConnected.uIcc_subset hk.mem (hDJ hb))
  set e := flapMap q k γ c (h / c) with he
  set U : Set ℂ := {z | 9 / 10 < ‖z‖ ∧ ‖z‖ < 8} with hU
  set K := bandSet (thinBand (1 / 4) fun _ : Fin 1 => k) with hK
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hKk : K ⊆ bandSet fun _ : Fin 1 => k :=
    bandSet_thinBand_subset _ (by norm_num) (by norm_num)
  have hCK : Disjoint (C : Set M) K := hCk.mono_right hKk
  have hring : e '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} = K := image_ring hq hk hγ
  have heK : ∀ z ∈ U, 2 < ‖z‖ → e z ∉ K := fun z hz hz2 h =>
    hz2.not_ge ((flapMap_mem_thinBand_iff hq hk hγ (by linarith) hz.2).1 h)
  have heC : ∀ z ∈ U, e z ∈ (C : Set M) ↔ |z.im + 4| ≤ 1 / 2 := fun z hz =>
    flapMap_mem_iff hk hγ hγD hC hCk hz.1 hz.2
  have hi : InjOn e U := injOn_flapMap hq hk hγ
  have himm := fun z (hz : z ∈ U) => immersion_flapMap hq hk hγ hz.1 hz.2
  obtain ⟨L₁, hL₁, hLL₁⟩ := bandIsotopic_union_thinBand hk.isBandFamily hCk (w := 1 / 4)
    (by norm_num) (by norm_num) hL
  set A : Set ℂ := closedBall 0 7 \ ball 0 1 with hA
  have hmem : ∀ z : ℂ, z ∈ A ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 7 := fun z => by
    rw [hA, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]
  have hAU : A ⊆ U := fun z hz =>
    ⟨by linarith [((hmem z).1 hz).1], by linarith [((hmem z).1 hz).2]⟩
  have hring' : A ∩ ring 0 1 = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
    ext z
    rw [mem_inter_iff, hmem, ring, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun h => ⟨h.1.1, by linarith [h.2.1]⟩,
      fun h => ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2], h.1⟩⟩
  set V : Set ℂ := {z | ‖z‖ < 7} ∩ U with hV
  have hVo : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter hUo
  -- the other components outside the annulus
  set R : Set M := (C : Set M) \ e '' V with hR
  have hRcl : IsClosed R := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxC : x ∈ (C : Set M)
    · obtain ⟨z, hz, rfl⟩ : x ∈ e '' V := not_not.1 fun h => hx ⟨hxC, h⟩
      filter_upwards [eventually_mem_image hq hk hγ hγD C.isClosed_coe hC hCk hz.2.1 hz.2.2
        (hVo.mem_nhds hz)] with y hy hy'
      exact hy'.2 (hy hy'.1)
    · filter_upwards [C.isClosed_coe.isOpen_compl.mem_nhds hxC] with y hy hy'
      exact hy hy'.1
  obtain ⟨L', hL₁L', hL'⟩ := exists_localSlide (e := e) (U := U) (L := L₁) hUo hAU
    (fun z hz => (himm z hz).1.contMDiffWithinAt) hi (fun z hz => (himm z hz).2) hRcl
    (disjoint_left.2 fun x hx ⟨z, hz, h⟩ => hx.2 ⟨z, ⟨mem_ball_zero_iff.1 hz.1,
      hAU ⟨ball_subset_closedBall hz.1, hz.2⟩⟩, h⟩)
    (by
      rw [hL₁, inter_union_distrib_left, image_union, hring', hring, ← union_assoc,
        union_right_comm]
      refine congrArg (· ∪ K) (Subset.antisymm (fun x hx => ?_) (union_subset sdiff_subset ?_))
      · by_cases h : x ∈ e '' V
        · obtain ⟨z, hz, rfl⟩ := h
          have hz' := (heC z hz.2).1 hx
          exact Or.inr ⟨z, ⟨(hmem z).2 ⟨by linarith [two_lt_norm_of_abs_im_add_le hz'],
            le_of_lt hz.1⟩, hz'⟩, rfl⟩
        · exact Or.inl ⟨hx, h⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact (heC z (hAU hz.1)).2 hz.2)
  rw [inter_union_distrib_left, image_union, hring', hring, ← union_assoc, union_right_comm] at hL'
  set S := A ∩ {z | |z.im + 4 - lift z.re| ≤ 1 / 2}
  have hS : IsClosed (e '' S) := by
    have h1 : IsCompact S := (((isCompact_closedBall 0 7).diff isOpen_ball).inter_right (isClosed_le
      (((Complex.continuous_im.add continuous_const).sub
        (contDiff_lift.continuous.comp Complex.continuous_re)).abs)
      continuous_const))
    exact (h1.image_of_continuousOn fun z hz =>
      (himm z (hAU hz.1)).1.continuousAt.continuousWithinAt).isClosed
  have hRK : Disjoint (R ∪ e '' S) K := by
    refine (hCK.mono_left sdiff_subset).union_left (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact heK z (hAU hz.1) (neg_im_div_two_lt_of_lift hz.2).2
  have hKcl : IsClosed K := by
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : FramedLink (𝓡 3) M, (K₀ : Set M) = K :=
      ⟨⟨K, _, _, hk.isBandFamily.thinBand (by norm_num) (by norm_num), rfl⟩, rfl⟩
    exact hK₀ ▸ K₀.isClosed_coe
  obtain ⟨C', hC'⟩ := exists_coe_eq_of_isClosed L' (hRcl.union hS) hKcl hRK hL'
  refine ⟨C', L', .trans _ _ _ (.rel _ _ (Or.inl hLL₁.isotopic)) hL₁L', by rw [hC', hL'],
    hC' ▸ hRK, fun p hp => ?_, fun x hx hxk => ?_⟩
  · have hp' : p ∈ box J r h :=
      ⟨hp.1, by linarith [hp.2.1, hk.pos], by linarith [hp.2.2, hk.pos]⟩
    rw [hC']
    constructor
    · rintro (⟨h1, h2⟩ | ⟨z, hz, h1⟩)
      · obtain ⟨h3, h4⟩ := (hC p hp').1 h1
        refine ⟨Finset.mem_erase.2 ⟨fun h5 => h2 ?_, h3⟩, h4⟩
        have h6 := hγD.eq _ h4
        obtain ⟨z, h7, h8, h9⟩ := exists_flapMap_eq hk hγ (t := τ p.1.2) (u := p.2)
          ((hγD.mem_Icc_iff _).1 (by rw [h6]; exact ⟨rfl, h4⟩)) (abs_lt.2 hp.2)
        exact ⟨z, ⟨h8, hAU ((hmem z).2 ⟨h7, h8.le⟩)⟩, h9.trans (by rw [h6, ← h5])⟩
      · exact ((neg_im_div_two_lt_of_lift hz.2).1.not_ge
          (abs_re_le_of_flapMap_eq hq hk hγ (hAU hz.1).1 (hAU hz.1).2 hp h1)).elim
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
      have h5 := (hC p hp').2 ⟨h4, h2⟩
      refine Or.inl ⟨h5, ?_⟩
      rintro ⟨z, hz, h6⟩
      have h7 := height_mem_Icc_iff.2 ((heC z hz.2).1 (h6 ▸ h5))
      have h8 := im_neg_of_two_le_height (show 2 ≤ height z by linarith [h7.1])
      have h9 : -2 < height z := by linarith [h7.1]
      rw [he, hk.flapMap_of_im_neg hγ h8 h9] at h6
      exact h3 ((congrArg (fun p => p.1.1) (hq.injOn (hk.mem_box hγ h8 h9) hp' h6)).symm.trans
        ((hγD.mem_Icc_iff _).2 h7).1)
  · have hxU : ∀ z ∈ U, e z ≠ x := fun z hz h => (flapMap_mem_union hk hγ hz.1 hz.2).elim
      (fun h' => hx (h ▸ h')) fun h' => hxk (h ▸ h')
    rw [hC']
    constructor
    · rintro (h | ⟨z, hz, h⟩)
      · exact h.1
      · exact (hxU z (hAU hz.1) h).elim
    · exact fun h => Or.inl ⟨h, fun ⟨z, hz, h'⟩ => hxU z hz.2 h'⟩

end FurtherNotions.KirbySlide

end
