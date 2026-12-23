/-
Pushing a star-like ball across the puck keeps it star-like.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.FreeSide

/-!
# Stretching the cap

Where a ball star-like from a level outside the box of a standard cut has the cap and the wall
above it, a squeezed model push is joined to the identity by maps under which the cap only moves
down on a longer wall. Its apex stays the only new tangency, and the ball stays star-like.

## Main results

* `HandleCalculus.Gamma4.Cut.Sides.exists_pushStar`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow capProfile cutBox)

namespace Cut.Sides

variable {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ z₀ : ℝ}

/-- **The push keeps the star.** A squeeze of the region makes a model push miss all of the
boundary of the upper ball but cap and wall, and the push is the end of a path along which the
images of the upper ball are star-like from the same level. -/
theorem exists_pushStar (h : Cut.standard.Sides B B₁ B₂ κ P Q) (hB₂ : IsStarAt B₂ z₀)
    (hz : z₀ < -5 ∨ 5 / 2 ≤ z₀) (hside : ((0 : ℂ), (5 / 2 : ℝ)) ∈ B₂ ↔ 5 / 2 ≤ z₀)
    {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hχ : IsPushModel χ) :
    ∃ S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∃ U, IsOpen U ∧ pushBody ⊆ U ∧ ∀ p ∈ U, S p = p) ∧
      IsClearOn B₂ S ∧ ∃ Y : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Y ∧ (∀ p, Y 0 p = p) ∧
        (∀ p, Y 1 p = pushBy S χ p) ∧ ∀ t, IsStarAt (Y t '' B₂) z₀ := by
  obtain ⟨⟨-, -, e₂⟩, -, hPb, -⟩ := h.standard_frontier
  have hκ := h.pos
  set O : Set (ℂ × ℝ) := ball (0 : ℂ) (1 + κ / 2) ×ˢ Ioo (-14 / 3 : ℝ) 3
  set K : Set (ℂ × ℝ) := closedBall (0 : ℂ) (1 + κ / 2) ×ˢ Icc (-14 / 3 : ℝ) 3
  have hOK : O ⊆ K := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hbody : pushBody ⊆ O := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := of_mem_pushBody hp
    have : ‖p.1‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).1 (h3.trans (Canon.Alexander.capProfile_le_one _))
    exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩
  obtain ⟨Sp, -, ⟨U, hU, hBU, hSU⟩, hSw, -, -, hS1⟩ :=
    exists_regionSqueeze (isOpen_ball.prod isOpen_Ioo : IsOpen O) hbody
  set S := Sp 1
  have hKbox : ∀ p ∈ K, p ∈ cutBox κ := fun p hp =>
    ⟨closedBall_subset_closedBall (by linarith) hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hwall : ∀ p ∈ frontier B₂, p ∈ K → p ∈ pushWall := fun p hp hk => by
    rcases e₂.subset hp with hp' | hp'
    · obtain ⟨h1, h2⟩ := hPb.subset ⟨hp', hKbox p hk⟩
      exact Or.inr ⟨h1, h2.1⟩
    · exact Or.inl hp'
  have hwallf : ∀ p ∈ pushWall, p.2 ≤ 5 → p ∈ frontier B₂ := by
    rintro p (hp | ⟨h1, h2⟩) h5
    · exact e₂.symm.subset (Or.inr hp)
    · exact e₂.symm.subset
        (Or.inl (hPb.symm.subset (show p ∈ cylinder (Icc 2 5) from ⟨h1, h2, h5⟩)).1)
  have hclear : IsClearOn B₂ S := by
    ext p
    simp only [mem_inter_iff, mem_preimage, and_congr_left_iff]
    intro hp
    constructor
    · intro hf
      have hw := hwall _ hf (hOK (hS1 hp))
      have : S (S p) = S p := hSw 1 _ hw
      rwa [S.injective this] at hw
    · intro hw
      rw [show S p = p from hSw 1 p hw]
      exact hwallf p hw (by linarith [hp.2.2])
  -- the path
  obtain ⟨h1, hm, hfix, hdrop⟩ := id hχ
  obtain ⟨X, hX, hX1, hXm, hXf, hX0, hXe, hX2⟩ :=
    exists_verticalPath (χ₀ := Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (fun _ => rfl) h1
      (fun _ => strictMono_id) hm (fun _ _ => rfl) hfix
  have hXout : ∀ t, ∀ p ∉ pushRegion, X t p = p := fun t p hp => hXf t p (hfix p hp).symm
  set Y : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => pushBy S (X t)
  have hY : IsDiffeoPath Y := (hX.const_trans S.symm).trans_const S
  have hYS : ∀ t q, Y t (S q) = S (X t q) := fun t q => pushBy_apply _ _ q
  refine ⟨S, ⟨U, hU, hBU, hSU 1⟩, hclear, Y, hY, fun p => ?_, fun p => ?_, fun t => ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, S q = p := S.surjective p
    rw [hYS, hX0, Diffeomorph.coe_refl, id]
  · simp only [Y, hXe]
  set σ := Real.smoothTransition t with hσdef
  have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hfixed : ∀ p ∉ K, Y t p = p := fun p hp => by
    obtain ⟨q, rfl⟩ : ∃ q, S q = p := S.surjective p
    rw [hYS, hXout t q fun hq => hp (hOK (hS1 hq))]
  -- on the wall
  have hcap : ∀ (u : ℂ) (w : ℝ), ‖u‖ ≤ 1 → w ∈ Icc (2 - 1 : ℝ) 2 → X t (u, w) = (u, w - 5 * σ) := by
    intro u w hu hw
    refine Prod.ext (hX1 t _) ?_
    rw [hX2, hdrop (u, w) hu ⟨by linarith [hw.1], hw.2⟩]
    show (1 - σ) * w + σ * (w - 5) = w - 5 * σ
    ring
  have htop : ∀ (u : ℂ) (w : ℝ), 5 / 2 ≤ w → X t (u, w) = (u, w) := fun u w hw =>
    hXout t _ fun hm => by linarith [hm.2.2]
  have hmove : ∀ q ∈ pushWall, q.2 < 5 / 2 → X t q ∈ pushBody ∧ (X t q).2 < 5 / 2 := by
    rintro ⟨u, w⟩ hq (hw : w < 5 / 2)
    have hlt : (X t (u, w)).2 < 5 / 2 := by
      have := hXm t u hw
      simp only at this
      rwa [htop u _ le_rfl] at this
    refine ⟨?_, hlt⟩
    rcases hq with hq | hq
    · obtain ⟨hw2, hu⟩ := Canon.Alexander.mem_capBelow_bounds hq
      simp only at hw2 hu
      rw [hcap u w hu hw2] at hlt ⊢
      refine mem_pushBody (by linarith [hw2.1, hσ.2]) (by linarith) ?_
      show ‖u‖ ^ 2 ≤ capProfile (-3 - (w - 5 * σ))
      rw [show ‖u‖ ^ 2 = capProfile (2 - w) from hq.2]
      exact Canon.Alexander.antitone_capProfile (by linarith [hσ.2])
    · obtain ⟨hu, hw2 : (2 : ℝ) ≤ w⟩ := hq
      have hlo : 2 - 5 * σ ≤ (X t (u, w)).2 := by
        have := (hXm t u).monotone hw2
        rwa [hcap u 2 hu.le ⟨by norm_num, le_rfl⟩] at this
      refine mem_pushBody (by linarith [hσ.2]) hlt.le ?_
      rw [hX1, bodyProfile_eq_one (by linarith [hσ.2])]
      simp [hu]
  have hon : ∀ q ∈ pushWall, Y t q = X t q := fun q hq => by
    conv_lhs => rw [← show S q = q from hSw 1 q hq]
    rw [hYS]
    rcases lt_or_ge q.2 (5 / 2) with hq2 | hq2
    · exact hSU 1 _ (hBU (hmove q hq hq2).1)
    · rw [show X t q = q from htop q.1 q.2 hq2]
      exact hSw 1 q hq
  have hpre : ∀ q ∈ frontier B₂, Y t q ∈ K → q ∈ pushWall := fun q hq hk =>
    hwall q hq (by_contra fun hn => hn (hfixed q hn ▸ hk))
  have hfr : frontier (Y t '' B₂) = Y t '' frontier B₂ :=
    ((Y t).toHomeomorph.image_frontier B₂).symm
  refine ⟨?_, fun x τ hτ => ?_⟩
  · have hlev : ∀ q ∈ frontier B₂, (Y t q).2 = z₀ ∨ q.2 = z₀ → Y t q = q := by
      intro q hq hqz
      by_cases hk : q ∈ K
      · have hw := hwall q hq hk
        rw [hon q hw] at hqz ⊢
        rcases lt_or_ge q.2 (5 / 2) with hq2 | hq2
        · exfalso
          obtain ⟨hb, hlt⟩ := hmove q hw hq2
          have h4 := (of_mem_pushBody hb).1
          have h3 := (of_mem_pushWall hw).1
          rcases hz with hz | hz <;> rcases hqz with hqz | hqz <;> linarith
        · exact htop q.1 q.2 hq2
      · exact hfixed q hk
    have e : frontier (Y t '' B₂) ∩ Prod.snd ⁻¹' {z₀} = frontier B₂ ∩ Prod.snd ⁻¹' {z₀} := by
      rw [hfr]
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
      intro hp
      constructor
      · rintro ⟨q, hq, rfl⟩
        rwa [hlev q hq (Or.inl hp)]
      · exact fun hp' => ⟨p, hp', hlev p hp' (Or.inr hp)⟩
    rw [e]
    exact hB₂.1
  by_cases hxK : x ∈ K
  swap
  · refine hB₂.2 x τ (hτ.of_image_of_eqOn ?_)
    exact eventually_of_mem
      (((isClosed_closedBall.prod isClosed_Icc).isOpen_compl).mem_nhds hxK) hfixed
  obtain ⟨φ₂, -, rfl⟩ := id h.isBall₂
  rw [← image_trans] at hτ
  have hxf : x ∈ Y t '' frontier (φ₂ '' unitBall) := by
    rw [← hfr, ← image_trans, frontier_image_unitBall]
    exact (isTangency_image_iff.1 hτ).1
  obtain ⟨q, hq, rfl⟩ := hxf
  have hw := hpre q hq hxK
  rw [hon q hw] at hxK hτ ⊢
  set k : ℝ → ℝ := fun w => capProfile (2 - 5 * σ - w)
  have hksurf : ‖(X t q).1‖ ^ 2 = k (X t q).2 := by
    obtain ⟨u, w⟩ := q
    rcases hw with hw | ⟨hu, hw2 : (2 : ℝ) ≤ w⟩
    · obtain ⟨hw2, hu⟩ := Canon.Alexander.mem_capBelow_bounds hw
      rw [hcap u w hu hw2]
      show ‖u‖ ^ 2 = capProfile (2 - 5 * σ - (w - 5 * σ))
      rw [show 2 - 5 * σ - (w - 5 * σ) = 2 - w by ring]
      exact hw.2
    · have := (hXm t u).monotone hw2
      simp only at this hu
      rw [hcap u 2 hu.le ⟨by norm_num, le_rfl⟩] at this
      rw [hX1]
      show ‖u‖ ^ 2 = capProfile _
      rw [hu, Canon.Alexander.capProfile_of_nonpos (by linarith), one_pow]
  have hkc : ContDiff ℝ ∞ k :=
    Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_id)
  have hx1 : (X t q).1 = 0 := by
    refine fst_eq_zero_of_isTangency hkc hτ hksurf ?_
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
      (show (X t q).2 ∈ Iio (5 : ℝ) from by
        show (X t q).2 < 5
        linarith [hxK.2.2])] with y hy h0
    replace h0 : ‖y.1‖ ^ 2 = capProfile (2 - 5 * σ - y.2) := sub_eq_zero.1 h0
    have hmem : y ∈ frontier (φ₂.trans (Y t) '' unitBall) := by
      rw [image_trans, hfr]
      rcases le_or_gt y.2 (2 - 5 * σ) with hy2 | hy2
      · have hc : (y.1, y.2 + 5 * σ) ∈ capBelow 2 :=
          ⟨by show y.2 + 5 * σ ≤ 2; linarith, by
            show ‖y.1‖ ^ 2 = capProfile (2 - (y.2 + 5 * σ))
            rw [h0]; ring_nf⟩
        obtain ⟨hb, hu⟩ := Canon.Alexander.mem_capBelow_bounds hc
        refine ⟨(y.1, y.2 + 5 * σ), hwallf _ (Or.inl hc) (by linarith [hb.2]), ?_⟩
        rw [hon _ (Or.inl hc), hcap _ _ hu hb, add_sub_cancel_right]
      · obtain ⟨⟨u, w⟩, hqy⟩ : ∃ q, X t q = y := (X t).surjective y
        have hu : u = y.1 := by rw [← hqy, hX1]
        rw [Canon.Alexander.capProfile_of_nonpos (by linarith), ← hu] at h0
        have hun : ‖u‖ = 1 := (sq_eq_one_iff.1 h0).resolve_right fun h' => by
          linarith [norm_nonneg u]
        have hw2 : 2 ≤ w := by
          by_contra! hlt
          have := hXm t u hlt
          simp only at this
          rw [hqy, hcap u 2 hun.le ⟨by norm_num, le_rfl⟩] at this
          linarith
        have hw5 : w ≤ 5 := by
          by_contra! hgt
          rw [htop u w (by linarith)] at hqy
          rw [← hqy] at hy
          linarith [show w < 5 from hy]
        have hw' : (u, w) ∈ pushWall := Or.inr ⟨hun, hw2⟩
        exact ⟨(u, w), hwallf _ hw' hw5, (hon _ hw').trans hqy⟩
    rwa [frontier_image_unitBall] at hmem
  have hx2 : (X t q).2 = 1 - 5 * σ := by
    have h0 := hksurf
    simp only [k] at h0
    rw [hx1, Canon.Alexander.capProfile_eq_mul] at h0
    simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
      (Canon.Alexander.capFactor_pos _).ne', or_false] at h0
    linarith
  have hiff : τ < 0 ↔ 5 / 2 ≤ z₀ := by
    have hfix52 : Y t ((0 : ℂ), (5 / 2 : ℝ)) = ((0 : ℂ), (5 / 2 : ℝ)) := by
      have hb : ((0 : ℂ), (5 / 2 : ℝ)) ∈ pushBody :=
        Or.inl ⟨by simp, by norm_num, le_rfl⟩
      have hS : S ((0 : ℂ), (5 / 2 : ℝ)) = ((0 : ℂ), (5 / 2 : ℝ)) := hSU 1 _ (hBU hb)
      conv_lhs => rw [← hS]
      rw [hYS, htop _ _ le_rfl, hS]
    rw [mul_neg_iff_mem_above (z := 1 - 5 * σ) (z' := 5 / 2)
      (by rwa [← hx2, ← hx1]) (by linarith [hσ.1]) fun w hw' hm => ?_, image_trans, ← hside]
    · conv_lhs => rw [← hfix52]
      exact (Y t).injective.mem_set_image
    rw [image_trans, hfr] at hm
    obtain ⟨p, hp, hpw⟩ := hm
    have hpK : ((0 : ℂ), w) ∈ K :=
      ⟨by simp; positivity, by linarith [hw'.1, hσ.2], by linarith [hw'.2]⟩
    have hpW := hpre p hp (hpw ▸ hpK)
    rw [hon p hpW] at hpw
    obtain ⟨u, v⟩ := p
    have hu : u = 0 := by
      have := congrArg Prod.fst hpw
      rwa [hX1] at this
    subst hu
    rcases hpW with hc | hc
    · obtain ⟨hb, -⟩ := Canon.Alexander.mem_capBelow_bounds hc
      have hv := hc.2
      rw [Canon.Alexander.capProfile_eq_mul] at hv
      simp only [norm_zero, zero_pow two_ne_zero, zero_eq_mul,
        (Canon.Alexander.capFactor_pos _).ne', or_false] at hv
      rw [hcap 0 v (by simp) hb] at hpw
      linarith [congrArg Prod.snd hpw, hw'.1, show (0 : ℝ) = 1 - (2 - v) from hv.symm]
    · simpa using hc.1
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul (isTangency_image_iff.1 hτ).2.2.ne'
  rw [hx2]
  rcases hz with hz | hz
  · exact mul_pos (by linarith [hσ.2]) (lt_of_le_of_ne
      (not_lt.1 fun hn => by linarith [hiff.1 hn]) hτ0.symm)
  · exact mul_pos_of_neg_of_neg (by linarith [hσ.1]) (hiff.2 hz)

end Cut.Sides

end HandleCalculus.Gamma4

end
