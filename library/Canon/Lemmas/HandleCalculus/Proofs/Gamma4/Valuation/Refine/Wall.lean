/-
A star-like ball with its level in the box of a cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.FreeSide
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.StarChange

/-!
# Levels in the box of a cut

If a star-like ball has its level among the heights of the box of a standard cut, then between
these heights its boundary is the wall alone, and the ball is star-like from every height there.

## Main results

* `HandleCalculus.Gamma4.Cut.Sides.isStarAt_of_mem_Ioo`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow cutBox)

variable {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}

/-- Above the level of a star-like ball whose slice is the unit circle, the boundary stays on the
wall as long as it does so inside a wider cylinder. -/
theorem norm_fst_eq_one_of_slab (hB : IsBall B) (hst : IsStarAt B z₀) (hκ : 0 < κ) {b : ℝ}
    (hin : ∀ p ∈ frontier B, ‖p.1‖ < 1 + κ → p.2 ∈ Ico z₀ b → ‖p.1‖ = 1)
    (hS : ∀ p ∈ frontier B, p.2 = z₀ → ‖p.1‖ = 1) :
    ∀ p ∈ frontier B, p.2 ∈ Ico z₀ b → ‖p.1‖ = 1 := by
  by_contra! hex
  obtain ⟨p, hp, hpz, hp1⟩ := hex
  set W := frontier B ∩ {q | z₀ ≤ q.2 ∧ q.2 ≤ p.2 ∧ 1 + κ ≤ ‖q.1‖}
  have hW : IsCompact W := hB.isCompact_frontier.inter_right
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const continuous_fst.norm)))
  have hpW : p ∈ W := ⟨hp, hpz.1, le_rfl, le_of_not_gt fun h => hp1 (hin p hp h hpz)⟩
  obtain ⟨m, ⟨hm, hm0, hmp, hmn⟩, hmin⟩ :=
    hW.exists_isMinOn ⟨p, hpW⟩ continuous_snd.continuousOn
  have hmz : z₀ < m.2 := hm0.lt_of_ne fun h => by linarith [hS m hm h.symm]
  -- nothing of the boundary is lower near `m`
  have hlow : ∀ q ∈ frontier B, 1 < ‖q.1‖ → z₀ ≤ q.2 → m.2 ≤ q.2 := by
    intro q hq hq1 hqz
    by_contra! hlt
    refine hlt.not_ge (hmin ⟨hq, hqz, by linarith, le_of_not_gt fun h => ?_⟩)
    linarith [hin q hq h ⟨hqz, by linarith [hpz.2]⟩]
  -- the column below `m` and the ray from its foot are outside
  set Y := (fun w : ℝ => (m.1, w)) '' Ico z₀ m.2 ∪ (fun s : ℝ => (s • m.1, z₀)) '' Ici 1
  have hY : IsPreconnected Y := IsPreconnected.union (m.1, z₀) ⟨z₀, left_mem_Ico.2 hmz, rfl⟩
    ⟨1, mem_Ici.2 le_rfl, by simp⟩
    (isPreconnected_Ico.image _ (continuous_const.prodMk continuous_id).continuousOn)
    (isPreconnected_Ici.image _ ((continuous_id.smul continuous_const).prodMk
      continuous_const).continuousOn)
  have hd : Disjoint Y (frontier B) := by
    rw [disjoint_left]
    rintro _ (⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩) hq
    · linarith [hlow _ hq (by show 1 < ‖m.1‖; linarith) hw.1, hw.2,
        show ((m.1, w) : ℂ × ℝ).2 = w from rfl]
    · have := hS _ hq rfl
      simp only [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (mem_Ici.1 hs))] at this
      nlinarith [mem_Ici.1 hs, mul_le_mul_of_nonneg_right (mem_Ici.1 hs) (norm_nonneg m.1)]
  have hout : Y ⊆ Bᶜ := by
    refine (hB.subset_interior_or_compl hY hd).resolve_left fun hs => ?_
    obtain ⟨r, hr⟩ := hB.isCompact.isBounded.exists_norm_le
    set s := max 1 ((r + 1) / ‖m.1‖)
    have hn : 0 < ‖m.1‖ := by linarith
    have h1 : r + 1 ≤ ‖((s • m.1, z₀) : ℂ × ℝ)‖ := by
      refine le_trans ?_ (norm_fst_le _)
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      calc r + 1 = (r + 1) / ‖m.1‖ * ‖m.1‖ := (div_mul_cancel₀ _ hn.ne').symm
        _ ≤ s * ‖m.1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le
    linarith [hr _ (interior_subset (hs (Or.inr ⟨s, mem_Ici.2 (le_max_left _ _), rfl⟩)))]
  -- so the ball is above `m` near it
  set δ := m.2 - z₀
  have hN : ball m.1 (‖m.1‖ - 1) ×ˢ Ioo z₀ m.2 ⊆ Bᶜ := by
    have hc : IsPreconnected (ball m.1 (‖m.1‖ - 1) ×ˢ Ioo z₀ m.2) :=
      ((convex_ball _ _).prod (convex_Ioo (𝕜 := ℝ) _ _)).isPreconnected
    have hd' : Disjoint (ball m.1 (‖m.1‖ - 1) ×ˢ Ioo z₀ m.2) (frontier B) := by
      rw [disjoint_left]
      rintro q ⟨hq1, hq2⟩ hq
      refine hq2.2.not_ge (hlow q hq ?_ hq2.1.le)
      rw [mem_ball_iff_norm] at hq1
      linarith [norm_sub_norm_le m.1 q.1, norm_sub_rev m.1 q.1]
    refine (hB.subset_interior_or_compl hc hd').resolve_left fun hs => ?_
    have hw : (z₀ + m.2) / 2 ∈ Ioo z₀ m.2 := ⟨by linarith, by linarith⟩
    exact hout (Or.inl ⟨_, Ioo_subset_Ico_self hw, rfl⟩) (interior_subset
      (hs ⟨mem_ball_self (show (0 : ℝ) < ‖m.1‖ - 1 by linarith), hw⟩))
  obtain ⟨τ, hτ, hmt⟩ := exists_isTangency_of_ge hB (hB.frontier_subset hm) (by
    filter_upwards [((isOpen_ball (x := m.1) (ε := ‖m.1‖ - 1)).prod isOpen_Ioi).mem_nhds
      (show m ∈ ball m.1 (‖m.1‖ - 1) ×ˢ Ioi z₀ from ⟨mem_ball_self (by linarith), hmz⟩)]
      with q hq hqB
    by_contra! hlt
    exact hN ⟨hq.1, hq.2, hlt⟩ hqB)
  nlinarith [hst.2 m τ hmt]

namespace Cut.Sides

/-- **Between the heights of the box** the boundary is the wall, and all these heights are levels
of the star, when one of them is. -/
theorem isStarAt_of_mem_Ioo (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB : IsStarAt B z₀)
    (hz₀ : z₀ ∈ Ioo (-5 : ℝ) 5) :
    (∀ p ∈ frontier B, p.2 ∈ Ioo (-5 : ℝ) 5 → ‖p.1‖ = 1) ∧
      ∀ z ∈ Ioo (-5 : ℝ) 5, IsStarAt B z := by
  obtain ⟨-, hbox, -, -⟩ := h.standard_frontier
  have hκ := h.pos
  have hin : ∀ p ∈ frontier B, ‖p.1‖ < 1 + κ → p.2 ∈ Ioo (-5 : ℝ) 5 → ‖p.1‖ = 1 :=
    fun p hp hn hw => (hbox.subset ⟨hp, mem_closedBall_zero_iff.2 hn.le, hw.1.le, hw.2.le⟩).1
  have hcirc : ∀ (u : ℂ) (w : ℝ), ‖u‖ = 1 → w ∈ Ioo (-5 : ℝ) 5 → (u, w) ∈ frontier B :=
    fun u w hu hw => (hbox.symm.subset
      (show (u, w) ∈ cylinder (Icc (-5) 5) from ⟨hu, hw.1.le, hw.2.le⟩)).1
  -- the slice at the level
  have hS : ∀ p ∈ frontier B, p.2 = z₀ → ‖p.1‖ = 1 := by
    intro p hp hpz
    by_contra hne
    obtain ⟨q, ⟨hq, hqz⟩, hqU, hqV⟩ := hB.1.isPreconnected (Prod.fst ⁻¹' ball (0 : ℂ) (1 + κ))
      (Prod.fst ⁻¹' (closedBall (0 : ℂ) 1)ᶜ) (isOpen_ball.preimage continuous_fst)
      (isClosed_closedBall.isOpen_compl.preimage continuous_fst)
      (fun q _ => by
        rcases lt_or_ge ‖q.1‖ (1 + κ) with h1 | h1
        · exact Or.inl (mem_ball_zero_iff.2 h1)
        · exact Or.inr fun h2 => by linarith [mem_closedBall_zero_iff.1 h2])
      ⟨((1 : ℂ), z₀), ⟨hcirc 1 z₀ (by simp) hz₀, rfl⟩, by simp [hκ]⟩
      ⟨p, ⟨hp, hpz⟩, fun h2 => hne (hin p hp (by linarith [mem_closedBall_zero_iff.1 h2])
        (hpz ▸ hz₀))⟩
    exact hqV (mem_closedBall_zero_iff.2 (hin q hq (mem_ball_zero_iff.1 hqU) (hqz ▸ hz₀)).le)
  have hall : ∀ p ∈ frontier B, p.2 ∈ Ioo (-5 : ℝ) 5 → ‖p.1‖ = 1 := by
    intro p hp hw
    rcases le_total z₀ p.2 with hle | hle
    · exact norm_fst_eq_one_of_slab h.isBall hB hκ (b := 5)
        (fun q hq hn hq' => hin q hq hn ⟨by linarith [hq'.1, hz₀.1], hq'.2⟩) hS p hp ⟨hle, hw.2⟩
    · have hf : ∀ q, q ∈ frontier (flipSpace '' B) ↔ Cut.flipPoint q ∈ frontier B := fun q => by
        rw [show frontier (flipSpace '' B) = flipSpace '' frontier B from
          (flipSpace.toHomeomorph.image_frontier B).symm]
        exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, flipSpace_apply, Cut.flipPoint_flipPoint]; exact hy,
          fun hy => ⟨_, hy, by rw [flipSpace_apply, Cut.flipPoint_flipPoint]⟩⟩
      have hn : ∀ q, ‖(Cut.flipPoint q).1‖ = ‖q.1‖ := fun q => by
        simp [Cut.flipPoint, Cut.conjPlane]
      have hball : IsBall (flipSpace '' B) := by
        obtain ⟨φ, -, e⟩ := id h.isBall
        rw [← e, ← image_trans]
        exact isBall_image _
      have := norm_fst_eq_one_of_slab hball
        (hB.image_affine (a := 0) (by norm_num : (-1 : ℝ) ≠ 0) fun q => by simp [Cut.flipPoint])
        hκ (b := 5)
        (fun q hq hn' hq' => (hn q).symm.trans (hin _ ((hf q).1 hq) (by rwa [hn])
          ⟨by simp [Cut.flipPoint]; linarith [hq'.2],
            by simp [Cut.flipPoint]; linarith [hq'.1, hz₀.2]⟩))
        (fun q hq hq' => (hn q).symm.trans (hS _ ((hf q).1 hq) (by simp [Cut.flipPoint, hq'])))
        (Cut.flipPoint p) ((hf _).2 (by rwa [Cut.flipPoint_flipPoint]))
        ⟨by simp [Cut.flipPoint]; linarith, by simp [Cut.flipPoint]; linarith [hw.1]⟩
      rwa [hn] at this
  refine ⟨hall, fun z hz => ⟨?_, fun x τ hτ => ?_⟩⟩
  · have e : frontier B ∩ Prod.snd ⁻¹' {z} = sphere (0 : ℂ) 1 ×ˢ {z} := by
      ext q
      rw [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_sphere_zero_iff_norm,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hall q h1 (h2 ▸ hz), h2⟩,
        fun ⟨h1, h2⟩ => ⟨hcirc q.1 q.2 h1 (h2 ▸ hz), h2⟩⟩
    rw [e]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
      isConnected_singleton
  · have h0 := hB.2 x τ hτ
    obtain ⟨φ, himg, hx0, -⟩ := id hτ
    subst himg
    have hxf : x ∈ frontier (φ '' unitBall) := by rw [frontier_image_unitBall]; exact hx0
    have hout : x.2 ∉ Ioo (-5 : ℝ) 5 := fun hw => by
      have hx1 := hall x hxf hw
      have := fst_eq_zero_of_isTangency (k := fun _ => (1 : ℝ)) contDiff_const hτ
        (by rw [hx1]; norm_num) (by
          filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hw] with y hy h1
          have hy1 : ‖y.1‖ = 1 := (sq_eq_one_iff.1 (sub_eq_zero.1 h1)).resolve_right
            fun h' => by linarith [norm_nonneg y.1]
          have := hcirc y.1 y.2 hy1 hy
          rwa [Prod.mk.eta, frontier_image_unitBall] at this)
      rw [this, norm_zero] at hx1
      norm_num at hx1
    rcases not_and_or.1 hout with h5 | h5
    · have : τ < 0 := by
        by_contra! hle
        nlinarith [hz₀.1]
      exact mul_pos_of_neg_of_neg (by linarith [hz.1]) this
    · have : 0 < τ := by
        by_contra! hle
        nlinarith [hz₀.2]
      exact mul_pos (by linarith [hz.2]) this

end Cut.Sides

end HandleCalculus.Gamma4

end
