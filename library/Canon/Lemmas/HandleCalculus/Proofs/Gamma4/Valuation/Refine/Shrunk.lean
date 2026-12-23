/-
The balls of a cut while the pocket shrinks.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Shrink

/-!
# Star-like balls with a shrinking pocket

The free side of a cut of a star-like ball shrinks to the puck by a path of diffeomorphisms which
rests on the boundary of the other ball. All along it the pocket and the whole ball stay
star-like.

## Main results

* `HandleCalculus.Gamma4.Cut.Sides.exists_shrunk`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow capProfile cutBox)

/-- The boundary has no tangency at the foot of a vertical segment in it. -/
theorem not_isTangency_of_segment {B : Set (ℂ × ℝ)} {x : ℂ × ℝ}
    (h : ∀ᶠ w in 𝓝[≥] x.2, (x.1, w) ∈ frontier B) {τ : ℝ} : ¬ IsTangency B x τ := by
  rintro ⟨φ, rfl, -, -, hτ⟩
  have hd : HasDerivWithinAt (fun w => ballFun φ (x.1, w))
      (fderiv ℝ (ballFun φ) x (0, 1)) (Ici x.2) x.2 :=
    (((contDiff_ballFun φ).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)) rfl).hasDerivWithinAt
  have h0 : ∀ᶠ w in 𝓝[≥] x.2, ballFun φ (x.1, w) = 0 :=
    h.mono fun w hw => by rwa [frontier_image_unitBall] at hw
  rw [(uniqueDiffWithinAt_Ici x.2).eq_deriv _ hd
    ((hasDerivWithinAt_const x.2 _ (0 : ℝ)).congr_of_eventuallyEq h0
      (h0.self_of_nhdsWithin self_mem_Ici)), mul_zero] at hτ
  exact lt_irrefl _ hτ

namespace Cut.Sides

variable {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}

/-- **The pocket shrinks** to the puck with the whole ball star-like all along, while the boundary
of the other ball and everything above the middle of the lower wall rest. -/
theorem exists_shrunk (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB : IsStarAt B z₀)
    (hQz : ∀ p ∈ Q, p.2 ≠ z₀) (hz : z₀ ∉ Ioo (-5 : ℝ) (5 / 2)) :
    ∃ Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Θ ∧ (∀ p, Θ 0 p = p) ∧
      (∀ t p, -5 / 2 ≤ p.2 → Θ t p = p) ∧ (∀ t, ∀ p ∈ frontier B₂, Θ t p = p) ∧
      Θ 1 '' B₁ = puckBall ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Θ t '' B₁) (-5 / 2) ∧ IsStarAt (Θ t '' B) z₀ := by
  obtain ⟨a, a₁, ha, ha₁, ha0, ha₁0, htr⟩ := h.exists_transfer_lower
  obtain ⟨a', ha', ha'0, hka', hmem, -, -⟩ := h.free_signs hB hQz
  have hK := h.isPocket hB hQz
  obtain ⟨⟨e, e₁, e₂⟩, -, hPb, hQb⟩ := h.standard_frontier
  have hκ := h.pos
  have hka : ((-5 : ℝ) - z₀) * a < 0 := by
    have hiff : 0 < a ↔ 0 < a' := ha0.trans ha'0.symm
    rcases lt_or_gt_of_ne ha' with hn | hp
    · nlinarith [lt_of_le_of_ne (not_lt.1 (mt hiff.1 hn.not_gt)) ha]
    · nlinarith [hiff.2 hp]
  have ha₁pos : 0 < a₁ := ha₁0.2 hmem
  have hf₁ : frontier B₁ ⊆ B₁ := h.isBall₁.frontier_subset
  have hdisj : ∀ p ∈ B₁, p ∉ frontier B₂ := fun p hp hp' => by
    refine h.divides.frontier_subset.2 (fun h0 => ?_) hp' hp
    rw [Cut.standard_map] at h0
    have := hK.le_neg_one _ h0
    simp at this
    linarith
  -- the pocket is on one side of the level
  have hz5 : z₀ < -5 ∨ 5 / 2 ≤ z₀ := by
    by_contra! hcon
    rcases hcon.1.lt_or_eq with hlt | heq
    · exact hz ⟨hlt, hcon.2⟩
    · exact hQz ((1 : ℂ), (-5 : ℝ)) (hQb.symm.subset ⟨by simp, by norm_num⟩).1 heq
  have hlev : ∀ p ∈ B₁, p.2 ≠ z₀ := by
    intro p hp hpz
    have hz1 : z₀ < -5 := hz5.resolve_right fun h5 => by linarith [hK.le_neg_one p hp]
    have hd : Disjoint (Prod.snd ⁻¹' {z₀} : Set (ℂ × ℝ)) (frontier B₁) := disjoint_left.2
      fun q (hq : q.2 = z₀) hq' => by
        rcases e₁.subset hq' with h' | h'
        · exact hQz q h' hq
        · linarith [(Canon.Alexander.mem_capAbove_bounds h').1.1]
    have hc : IsPreconnected (Prod.snd ⁻¹' {z₀} : Set (ℂ × ℝ)) := by
      rw [show (Prod.snd ⁻¹' {z₀} : Set (ℂ × ℝ)) = univ ×ˢ {z₀} by ext; simp]
      exact isPreconnected_univ.prod isPreconnected_singleton
    rcases h.isBall₁.subset_interior_or_compl hc hd with hs | hs
    · obtain ⟨r, hr⟩ := h.isBall₁.isCompact.isBounded.exists_norm_le
      have h1 := hr _ (interior_subset (hs (show ((((|r| + 1 : ℝ)) : ℂ), z₀) ∈ _ from rfl)))
      have h2 := (norm_fst_le ((((|r| + 1 : ℝ)) : ℂ), z₀)).trans h1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      linarith [le_abs_self r]
    · exact hs hpz hp
  have hside : ∀ p ∈ B₁, 0 < (p.2 - z₀) * ((-5 : ℝ) - z₀) := by
    intro p hp
    have hB1c : IsPreconnected B₁ := by
      obtain ⟨φ, -, rfl⟩ := id h.isBall₁
      exact isPreconnected_unitBall.image _ φ.continuous.continuousOn
    have hord := (hB1c.image Prod.snd continuous_snd.continuousOn).ordConnected
    have h15 : ((1 : ℂ), (-5 : ℝ)) ∈ B₁ :=
      hf₁ (e₁.symm.subset (Or.inl (hQb.symm.subset ⟨by simp, by norm_num⟩).1))
    by_contra! hle
    obtain ⟨q, hq, hq'⟩ : z₀ ∈ Prod.snd '' B₁ := by
      refine hord.uIcc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ h15) ?_
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    exact hlev q hq hq'
  -- the neighbourhood of the low part of the pocket
  set F : Set (ℂ × ℝ) := frontier B₂ ∪ Prod.snd ⁻¹' {z₀}
  have hF : IsClosed F := isClosed_frontier.union (isClosed_singleton.preimage continuous_snd)
  obtain ⟨L, hL, hKL, hLF⟩ := exists_compact_between
    (h.isBall₁.isCompact.inter_right (isClosed_Iic (a := (-5 / 2 : ℝ)) |>.preimage continuous_snd))
    hF.isOpen_compl fun p hp hpF => hpF.elim (hdisj p hp.1) (hlev p hp.1)
  obtain ⟨φ₁, -, hφ₁, hrad⟩ := exists_star_marking h.isBall₁ hK.isStarAt
  obtain ⟨Θ, hΘ, hΘ0, hrest, hsh, hΘ1⟩ := hK.exists_shrink hφ₁.choose_spec.2.2.2.1
    (fun p hp hw hh => by
      have := hrad p hp hw.ne hh
      exact neg_of_mul_pos_right this (by linarith))
    isOpen_interior fun p hp hw => hKL ⟨hp, hw⟩
  have hLrest : ∀ t, ∀ p ∉ L, Θ t p = p := fun t p hp =>
    hrest t p (Or.inl fun hi => hp (interior_subset hi))
  have hFrest : ∀ t, ∀ p ∈ F, Θ t p = p := fun t p hp => hLrest t p fun hL' => hLF hL' hp
  have hnear : ∀ t p, p ∈ F ∨ -5 / 2 < p.2 → ∀ᶠ y in 𝓝 p, Θ t y = y := by
    rintro t p (hp | hp)
    · exact eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds fun hL' => hLF hL' hp)
        fun y hy => hLrest t y hy
    · exact eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds hp)
        fun y hy => hrest t y (Or.inr hy.le)
  refine ⟨Θ, hΘ, hΘ0, fun t p hp => hrest t p (Or.inr hp),
    fun t p hp => hFrest t p (Or.inl hp), hΘ1, fun t ht => ?_⟩
  obtain ⟨hsub, hneg⟩ := hsh t ht
  have hfr : ∀ X : Set (ℂ × ℝ), frontier (Θ t '' X) = Θ t '' frontier X := fun X =>
    ((Θ t).toHomeomorph.image_frontier X).symm
  -- a point which ends up high has been there
  have hhigh : ∀ y, -5 / 2 ≤ (Θ t y).2 → Θ t y = y := fun y hy =>
    (Θ t).injective (hrest t _ (Or.inr hy))
  -- the wall stays
  have hwall : ∀ u : ℂ, ‖u‖ = 1 → ∀ᶠ w in 𝓝[≥] (-5 / 2 : ℝ),
      (u, w) ∈ frontier (Θ t '' B₁) ∧ (u, w) ∈ frontier (Θ t '' B) := fun u hu => by
    filter_upwards [Ico_mem_nhdsGE (show (-5 / 2 : ℝ) < -2 by norm_num)] with w hw
    have hq : (u, w) ∈ Q :=
      (hQb.symm.subset (show (u, w) ∈ cylinder (Icc (-5) (-2)) from
        ⟨hu, by linarith [hw.1], by linarith [hw.2]⟩)).1
    rw [hfr, hfr]
    exact ⟨⟨_, e₁.symm.subset (Or.inl hq), hrest t _ (Or.inr hw.1)⟩,
      ⟨_, e.symm.subset (Or.inr hq), hrest t _ (Or.inr hw.1)⟩⟩
  have hQwall : ∀ p ∈ Q, p.2 = -5 / 2 → ‖p.1‖ = 1 := fun p hp hp2 => by
    have hb := hK.column p (hf₁ (e₁.symm.subset (Or.inl hp))) (by rw [hp2]; norm_num)
    exact (hQb.subset ⟨hp, Canon.Alexander.mem_cutBox hκ.le ((sq_le_one_iff₀
      (norm_nonneg _)).1 (hb.trans (Canon.Alexander.capProfile_le_one _)))
      (by rw [hp2]; norm_num) (by rw [hp2]; norm_num)⟩).1
  refine ⟨⟨?_, fun x τ hτ => ?_⟩, ?_, fun x τ hτ => ?_⟩
  · have heq : frontier (Θ t '' B₁) ∩ Prod.snd ⁻¹' {(-5 / 2 : ℝ)} =
        frontier B₁ ∩ Prod.snd ⁻¹' {(-5 / 2 : ℝ)} := by
      rw [hfr]
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
      intro hp
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hhigh y hp.ge]
      · exact fun hp' => ⟨p, hp', hrest t p (Or.inr hp.ge)⟩
    rw [heq]
    exact hK.isStarAt.1
  · rcases lt_trichotomy x.2 (-5 / 2) with hx | hx | hx
    · exact mul_pos_of_neg_of_neg (by linarith) (hneg x τ hτ hx)
    · exfalso
      obtain ⟨φ, himg, h0, -⟩ := id hτ
      have hxf : x ∈ frontier (Θ t '' B₁) := by rw [← himg, frontier_image_unitBall]; exact h0
      rw [hfr] at hxf
      obtain ⟨y, hy, rfl⟩ := hxf
      have hy0 := hhigh y hx.ge
      rw [hy0] at hx hτ
      have hyQ : y ∈ Q := (e₁.subset hy).resolve_right fun hc => by
        linarith [(Canon.Alexander.mem_capAbove_bounds hc).1.1]
      refine not_isTangency_of_segment ?_ hτ
      rw [hx]
      exact (hwall _ (hQwall y hyQ hx)).mono fun w hw => hw.1
    · exact hK.isStarAt.2 x τ (hτ.of_image_of_eqOn (hnear t x (Or.inr hx)))
  · have heq : frontier (Θ t '' B) ∩ Prod.snd ⁻¹' {z₀} = frontier B ∩ Prod.snd ⁻¹' {z₀} := by
      rw [hfr]
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
      intro hp
      have hfix : Θ t p = p := hFrest t p (Or.inr hp)
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [(Θ t).injective hfix]
      · exact fun hp' => ⟨p, hp', hfix⟩
    rw [heq]
    exact hB.1
  · obtain ⟨φ, himg, h0, -⟩ := id hτ
    have hxf : x ∈ frontier (Θ t '' B) := by rw [← himg, frontier_image_unitBall]; exact h0
    rw [hfr] at hxf
    obtain ⟨y, hy, rfl⟩ := hxf
    have hkeep : y ∈ F ∨ -5 / 2 < y.2 → 0 < ((Θ t y).2 - z₀) * τ := fun hy' => by
      have hy0 : Θ t y = y := (hnear t y hy').self_of_nhds
      rw [hy0] at hτ ⊢
      exact hB.2 y τ (hτ.of_image_of_eqOn (hnear t y hy'))
    rcases e.subset hy with (hy' | hy') | hy'
    · exact hkeep (Or.inl (Or.inl (e₂.symm.subset (Or.inl hy'))))
    · exact hkeep (Or.inr (by linarith [hy'.2.1]))
    rcases lt_trichotomy y.2 (-5 / 2) with hy2 | hy2 | hy2
    · have hx2 : (Θ t y).2 < -5 / 2 := by
        by_contra! hle
        rw [hhigh y hle] at hle
        linarith
      have h1 : IsTangency (Θ t '' B₁) (Θ t y) (τ * (a₁ / a)) :=
        (htr (Θ t) y _ hy').1 (by
          rwa [show a / a₁ * (τ * (a₁ / a)) = τ by field_simp])
      have h2 := hneg _ _ h1 hx2
      have h3 := hside _ (hsub (mem_image_of_mem _ (hf₁ (e₁.symm.subset (Or.inl hy')))))
      set d := (Θ t y).2 - z₀
      -- the signs of the level, of the axis and of the tangency
      have h4 : d * a < 0 := by
        by_contra! hle
        have h6 := mul_neg_of_pos_of_neg h3 hka
        nlinarith [mul_nonneg hle (mul_self_nonneg ((-5 : ℝ) - z₀))]
      have h5 : τ / a < 0 :=
        neg_of_mul_neg_left (b := a₁) (by rwa [show τ / a * a₁ = τ * (a₁ / a) by ring]) ha₁pos.le
      rw [show d * τ = d * a * (τ / a) by field_simp]
      exact mul_pos_of_neg_of_neg h4 h5
    · exfalso
      have hy0 : Θ t y = y := hrest t y (Or.inr hy2.ge)
      rw [hy0] at hτ
      refine not_isTangency_of_segment ?_ hτ
      rw [hy2]
      exact (hwall _ (hQwall y hy' hy2)).mono fun w hw => hw.2
    · exact hkeep (Or.inr hy2)

end Cut.Sides

end HandleCalculus.Gamma4

end
