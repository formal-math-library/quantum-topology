/-
The levels of the branched double cover of the three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CoverMap

/-!
# The levels of the branched double cover

On each level the size of the diagonal decreases with the distance from the core, and the padding
increases.  So each vector over the time of the level comes from one point.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerMap.strictAnti_coverSize`: the size decreases.
* `FurtherProofs.SkeinTriangle.IsInnerMap.injOn_coverMap` and
  `FurtherProofs.SkeinTriangle.IsInnerMap.exists_coverMap_eq`: each vector comes from one point.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

theorem padding_lt_padding {x y : ℝ} (hy : 1 < y) (h : x < y) : padding x < padding y := by
  obtain hx | hx := le_or_gt x 1
  · exact (padding_eq_zero hx).trans_lt (padding_pos hy)
  · exact mul_lt_mul h (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.pos_of_pos (sub_pos.2 hx)) (by linarith)

theorem eq_of_padding_eq {x y : ℝ} (hx : 0 < padding x) (h : padding x = padding y) : x = y := by
  obtain h' | h' | h' := lt_trichotomy x y
  · exact absurd h (padding_lt_padding (one_lt_of_padding_pos (hx.trans_eq h)) h').ne
  · exact h'
  · exact absurd h (padding_lt_padding (one_lt_of_padding_pos hx) h').ne'

/-- The padding is not bounded. -/
theorem exists_le_padding (y : ℝ) : ∃ x, 0 < x ∧ y ≤ padding x := by
  have h : 2 ≤ max 2 (y / expNegInvGlue 1) := le_max_left _ _
  refine ⟨max 2 (y / expNegInvGlue 1), by linarith, ?_⟩
  exact ((div_le_iff₀ (expNegInvGlue.pos_of_pos one_pos)).1 (le_max_right _ _)).trans
    (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (by linarith))

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ} {t : ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {m : ProjectivePlane → ProjectivePlane}
  {p p' : ProjectivePlane}

theorem IsClock.symm_apply (hc : IsClock τ c) (t : ℝ) : c.symm (c t) = t :=
  c.left_inv (hc.source_eq ▸ mem_univ t)

theorem IsClock.apply_ne (hc : IsClock τ c) (t : ℝ) : c t ≠ -1 := by
  have h := c.map_source (hc.source_eq ▸ mem_univ t)
  rwa [hc.target_eq] at h

namespace IsInnerMap

variable (hm : IsInnerMap τ c m)
include hm

/-! ### The size of the diagonal decreases with the distance from the core -/

/-- The size of the diagonal depends only on the level and on the distance from the core. -/
theorem coverSize_eq_of_norm_tube_eq (hp : p ∈ cutPlane) (hp' : p' ∈ cutPlane)
    (ha : angle p = angle p') (hw : ‖(tube 0 p).2‖ = ‖(tube 0 p').2‖) :
    coverSize τ c m p = coverSize τ c m p' := by
  simp only [coverSize, coneMap_one_fst, hm.share_eq _ hp hp' ha hw, ha]

/-- The size of the diagonal determines the distance from the core. -/
theorem norm_tube_eq_of_coverSize_eq (hp : p ∈ cutPlane) (hp' : p' ∈ cutPlane)
    (ha : angle p = angle p') (hw : (tube 0 p).2 ≠ 0) (hw' : (tube 0 p').2 ≠ 0)
    (hs : coverSize τ c m p = coverSize τ c m p') : ‖(tube 0 p).2‖ = ‖(tube 0 p').2‖ := by
  obtain ⟨r, h1, h2, h3⟩ := exists_monomial_mem (Equiv.refl _) (share_ne_zero_of_tube_ne_zero hw)
    hp'.2 (norm_pos_iff.2 hw')
  have h4 : (coneMap (1, m (monomial (Equiv.refl _) r p))).1 = (coneMap (1, m p)).1 := by
    rw [(hm.coverSize_spec h1).2, (hm.coverSize_spec hp).2,
      hm.coverSize_eq_of_norm_tube_eq h1 hp' h2 h3, hs, h2, ha]
  obtain ⟨r₁, hr₁⟩ := hm.exists_eq_monomial hp
  obtain ⟨r₂, hr₂⟩ := hm.exists_eq_monomial h1
  rw [monomial_monomial, Equiv.trans_refl] at hr₂
  have h5 : m (monomial (Equiv.refl _) r p) = m p := by
    rw [hr₁, hr₂]
    refine monomial_eq_of_share_eq fun j => ?_
    rw [← hr₁, ← hr₂, share_eq_re_coneMap, h4, ← share_eq_re_coneMap]
  rw [← h3, hm.injOn h1 hp (Prod.ext (h2.trans ha.symm) h5)]

theorem coverSize_rayPoint (hp : p ∈ cutPlane) (hw : (tube 0 p).2 ≠ 0) :
    coverSize τ c m (rayPoint (angle p, Real.log ‖(tube 0 p).2‖)) = coverSize τ c m p := by
  obtain ⟨h2, h3, h4⟩ := rayPoint_spec (x := (angle p, Real.log ‖(tube 0 p).2‖)) hp.2
  rw [Real.exp_log (norm_pos_iff.2 hw)] at h4
  exact hm.coverSize_eq_of_norm_tube_eq h2 hp h3 h4

section

variable (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include hc h₁ h₀

theorem contMDiffAt_coverSize_rayPoint {x : Circle × ℝ} (hx : x.1 ≠ -1) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun x => coverSize τ c m (rayPoint x)) x :=
  (hm.contMDiffAt_coverSize (rayPoint_spec hx).1 hc h₁ h₀).comp x contMDiff_rayPoint.contMDiffAt

theorem continuous_coverSize_rayPoint {z : Circle} (hz : z ≠ -1) :
    Continuous fun u => coverSize τ c m (rayPoint (z, u)) := continuous_iff_continuousAt.2 fun u =>
  ContinuousAt.comp (f := fun u : ℝ => (z, u))
    (hm.contMDiffAt_coverSize_rayPoint hc h₁ h₀ (x := (z, u)) hz).continuousAt
      (Continuous.prodMk_right z).continuousAt

/-- **The size of the diagonal decreases** with the distance from the core. -/
theorem strictAnti_coverSize {z : Circle} (hz : z ≠ -1) :
    StrictAnti fun u => coverSize τ c m (rayPoint (z, u)) := by
  have hR (u : ℝ) := rayPoint_spec (x := (z, u)) hz
  have h3 : Function.Injective fun u => coverSize τ c m (rayPoint (z, u)) := fun u u' h => by
    obtain ⟨h3, h4, h5⟩ := hR u
    obtain ⟨h6, h7, h8⟩ := hR u'
    have h9 := hm.norm_tube_eq_of_coverSize_eq h3 h6 (h4.trans h7.symm)
      (norm_pos_iff.1 ((Real.exp_pos u).trans_eq h5.symm))
      (norm_pos_iff.1 ((Real.exp_pos u').trans_eq h8.symm)) h
    rwa [h5, h8, Real.exp_eq_exp] at h9
  refine ((hm.continuous_coverSize_rayPoint hc h₁ h₀ hz).strictMono_of_inj h3).resolve_left
    fun h4 => ?_
  have h5 := norm_pos_iff.2 (tripleAxis_ne_zero τ (c.symm z))
  have h6 := mul_pos (hm.coverSize_spec (hR 0).1).1 h5
  set b := coverSize τ c m (rayPoint (z, 0)) * ‖tripleAxis τ (c.symm z)‖
  have h7 : b * (b⁻¹ + 1) ≤ 1 := by
    obtain ⟨h8, h9, h10⟩ := hR b⁻¹
    have h11 := (hm.coverSize_spec h8).1
    refine le_trans ?_ (hm.norm_mul_le h8)
    rw [(hm.coverSize_spec h8).2, norm_mul, Complex.norm_real, h10, h9,
      Real.norm_of_nonneg h11.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h4.monotone (inv_nonneg.2 h6.le)) h5.le)
      (Real.add_one_le_exp _) (by positivity) (mul_pos h11 h5).le
  rw [mul_add, mul_inv_cancel₀ h6.ne'] at h7
  linarith

theorem coverSize_lt_coverSize (hp : p ∈ cutPlane) (hp' : p' ∈ cutPlane) (ha : angle p = angle p')
    (hw : (tube 0 p).2 ≠ 0) (h : ‖(tube 0 p).2‖ < ‖(tube 0 p').2‖) :
    coverSize τ c m p' < coverSize τ c m p := by
  rw [← hm.coverSize_rayPoint hp hw,
    ← hm.coverSize_rayPoint hp' (norm_pos_iff.1 ((norm_nonneg _).trans_lt h)), ha]
  exact hm.strictAnti_coverSize hc h₁ h₀ hp'.2 (Real.log_lt_log (norm_pos_iff.2 hw) h)

end

variable (hh : IsSaddleRadius h) (hc : IsClock τ c)
include hh hc

/-! ### Each vector comes from one point -/

section

variable (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include h₁ h₀

theorem padding_le_of_coverMap_eq (hp : p ∈ cutPlane) (hp' : p' ∈ cutPlane)
    (ha : angle p = angle p') (hΘ : coverMap h τ c m p = coverMap h τ c m p') :
    padding ‖(tube 0 p').2‖ ≤ padding ‖(tube 0 p).2‖ := by
  have h1 := hm.coverSize_spec hp
  have h2 := hm.coverSize_spec hp'
  have h3 := congrArg Prod.fst hΘ
  rw [hm.coverMap_fst hp, hm.coverMap_fst hp'] at h3
  have h4 := congrArg (fun x => (coneMap x).1) hΘ
  simp only [hm.coneMap_coverMap hp hh, hm.coneMap_coverMap hp' hh, h1.2, h2.2, ← mul_assoc,
    ha] at h4
  have h5 : coverFactor h τ c m p * coverSize τ c m p =
      coverFactor h τ c m p' * coverSize τ c m p' := by
    exact_mod_cast mul_right_cancel₀ (tripleAxis_ne_zero τ _) h4
  by_contra! h6
  have h7 := one_lt_of_padding_pos ((padding_nonneg _).trans_lt h6)
  have h8 : ‖(tube 0 p).2‖ < ‖(tube 0 p').2‖ := by
    by_contra! h8
    obtain h8 | h8 := h8.eq_or_lt
    · exact h6.ne (congrArg padding h8).symm
    · exact h6.not_gt (padding_lt_padding (h7.trans h8) h8)
  obtain ⟨r, hr⟩ := hm.exists_coverMap_eq_monomial (h := h) hp
  obtain ⟨r', hr'⟩ := hm.exists_coverMap_eq_monomial (h := h) hp'
  have h9 := hm.coverSize_lt_coverSize hc h₁ h₀ hp hp' ha ((tube_ne_zero_iff hp.1 _ r).2 fun j => by
    rw [← hr, hΘ, hr']
    exact (tube_ne_zero_iff hp'.1 _ r').1 (norm_pos_iff.1 (one_pos.trans h7)) j) h8
  have h10 := hm.coverFactor_nonneg hp' hh
  nlinarith [h2.1]

/-- **Each vector comes from one point** of the level at most. -/
theorem injOn_coverMap : InjOn (fun p => (angle p, coverMap h τ c m p)) cutPlane := by
  intro p hp p' hp' hpp
  obtain ⟨ha, hΘ⟩ := Prod.mk.inj hpp
  have h1 := (hm.padding_le_of_coverMap_eq hh hc h₁ h₀ hp' hp ha.symm hΘ.symm).antisymm
    (hm.padding_le_of_coverMap_eq hh hc h₁ h₀ hp hp' ha hΘ)
  have h2 := congrArg Prod.fst hΘ
  rw [hm.coverMap_fst hp, hm.coverMap_fst hp', h1, add_left_inj] at h2
  have h3 (j : Fin 3) : share j (m p) = share j (m p') := by
    obtain h4 | h4 := (hm.coverFactor_nonneg hp hh).eq_or_lt
    · exact hm.share_eq j hp hp' ha
        (eq_of_padding_eq (hm.padding_pos_of_coverFactor_eq_zero hp hh h4.symm) h1)
    · have h5 := congrArg (fun x => (coneMap x).1) hΘ
      simp only [hm.coneMap_coverMap hp hh, hm.coneMap_coverMap hp' hh, ← h2] at h5
      rw [share_eq_re_coneMap, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h4.ne') h5,
        ← share_eq_re_coneMap]
  have h4 : coverWeight m p = coverWeight m p' :=
    funext fun j => by rw [coverWeight, coverWeight, h1, h3]
  refine hm.injOn hp hp' (Prod.ext ha ((monomial_coverMap (h := h) (τ := τ) (c := c)).symm.trans
    (Eq.trans ?_ (monomial_coverMap (h := h) (τ := τ) (c := c)))))
  rw [h2, h4, hΘ]

end

/-- The phases, the length and the diagonal determine the vector over a time and a place. -/
theorem coverMap_eq (hp : p ∈ cutPlane) {x : ℝ × ProjectivePlane} (ha : angle p = c t)
    (hx : 0 < x.1) (hx' : coneMap x = tripleMap h τ (t, (√3)⁻¹ • (coneMap x).2)) {r : Fin 3 → ℝ}
    (hr : m p = monomial (Equiv.refl _) r x.2) {f : ℝ} (hf : 0 ≤ f)
    (hf₁ : f + 3 * padding ‖(tube 0 p).2‖ = x.1)
    (hf₂ : f * (coneMap (1, m p)).1 = (coneMap x).1) : coverMap h τ c m p = x := by
  have h1 (j : Fin 3) : 0 < f + coverWeight m p j := by
    obtain h1 | h1 := hf.eq_or_lt
    · have h2 : 0 < padding ‖(tube 0 p).2‖ := by linarith
      have h3 := hm.share_ne_zero hp (norm_pos_iff.1 (one_pos.trans (one_lt_of_padding_pos h2))) j
      rw [← h1, zero_add]
      exact div_pos h2 ((share_nonneg _ _).lt_of_ne' h3)
    · exact add_pos_of_pos_of_nonneg h1 (coverWeight_nonneg m p j)
  have h2 := coneMap_stretch h1 (hm.coverWeight_mul_share hp)
  have h3 := (stretch_fst (l := f) (hm.coverWeight_mul_share hp)).trans hf₁
  have h4 : stretch (coverWeight m p) (m p) f = x := by
    refine Prod.ext h3 ?_
    have h5 (j : Fin 3) : share j (stretch (coverWeight m p) (m p) f).2 = share j x.2 := by
      have h5 := (congrArg Prod.fst h2).trans hf₂
      rw [coneMap_fst, coneMap_fst x, h3] at h5
      rw [share_eq_re_coneMap, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx.ne') h5,
        ← share_eq_re_coneMap]
    obtain ⟨r', hr'⟩ :
        ∃ r', (stretch (coverWeight m p) (m p) f).2 = monomial (Equiv.refl _) r' x.2 :=
      ⟨_, (congrArg (monomial (Equiv.refl _) _) hr).trans monomial_monomial⟩
    refine hr'.trans ((monomial_eq_of_share_eq fun j => ?_).trans monomial_refl)
    rw [← hr', h5, monomial_refl]
  have ht : c.symm (angle p) = t := by rw [ha, hc.symm_apply]
  have h5 : coverFactor h τ c m p = f := by
    refine hm.coverFactor_eq hp hh ?_
    rw [h4] at h2
    rw [h2, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hx'
    have h6 := congrArg Prod.fst hx'
    rw [(hm.coverSize_spec hp).2, ht, ← mul_assoc, ← Complex.ofReal_mul] at h6
    rw [ht]
    exact Complex.ofReal_injective (mul_right_cancel₀ (tripleAxis_ne_zero τ t) h6)
  rw [coverMap, h5, h4]

/-- **Each vector over a time and a place comes from a point.** -/
theorem exists_coverMap_eq (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) {x : ℝ × ProjectivePlane}
    (hx : 0 < x.1) (hx' : coneMap x = tripleMap h τ (t, (√3)⁻¹ • (coneMap x).2)) :
    ∃ p ∈ cutPlane, angle p = c t ∧ coverMap h τ c m p = x := by
  have hz := hc.apply_ne t
  have h1 : (coneMap x).1 = tripleRadius h τ (t, (√3)⁻¹ • (coneMap x).2) * tripleAxis τ t :=
    congrArg Prod.fst hx'
  set K := tripleRadius h τ (t, (√3)⁻¹ • (coneMap x).2)
  have hK : 0 ≤ K := tripleRadius_nonneg hh _
  have h2 : (coneMap (1, x.2)).1 = (K / x.1 : ℝ) * tripleAxis τ t := by
    rw [coneMap_fst] at h1
    have := Complex.ofReal_ne_zero.2 hx.ne'
    push_cast
    field_simp
    linear_combination h1
  have h3 (h : 0 < K) : ∃ p ∈ cutPlane, angle p = c t ∧ m p = x.2 :=
    hm.exists_eq (div_pos h hx) h2
  by_cases h4 : ∀ j, share j x.2 ≠ 0
  · have h5 (u : ℝ) := (hm.coverSize_spec (rayPoint_spec (x := (c t, u)) hz).1).1
    obtain ⟨u, hu⟩ : ∃ u,
        K / coverSize τ c m (rayPoint (c t, u)) + 3 * padding (Real.exp u) = x.1 := by
      refine mem_range_of_exists_le_of_exists_ge ?_ ?_ ?_
      · exact (continuous_const.div (hm.continuous_coverSize_rayPoint hc h₁ h₀ hz)
          fun u => (h5 u).ne').add
            (continuous_const.mul (contDiff_padding.continuous.comp Real.continuous_exp))
      · obtain h6 | h6 := hK.eq_or_lt
        · refine ⟨0, ?_⟩
          rw [← h6, zero_div, zero_add, Real.exp_zero, padding_eq_zero le_rfl, mul_zero]
          exact hx.le
        · obtain ⟨p, hp, ha, hpx⟩ := h3 h6
          obtain ⟨r, hr⟩ := hm.exists_eq_monomial hp
          have h7 : (tube 0 p).2 ≠ 0 := (tube_ne_zero_iff hp.1 _ r).2 (hr ▸ hpx ▸ h4)
          have h8 := hm.coverSize_rayPoint hp h7
          have h9 : K / x.1 = coverSize τ c m p := Complex.ofReal_injective (mul_right_cancel₀
            (tripleAxis_ne_zero τ t) (by
              rw [← h2, ← hpx, (hm.coverSize_spec hp).2, ha, hc.symm_apply]))
          have h10 := (hm.strictAnti_coverSize hc h₁ h₀ hz).antitone
            (min_le_right 0 (Real.log ‖(tube 0 p).2‖))
          refine ⟨min 0 (Real.log ‖(tube 0 p).2‖), ?_⟩
          rw [padding_eq_zero (Real.exp_le_one_iff.2 (min_le_left _ _)), mul_zero, add_zero,
            div_le_iff₀ (h5 _), ← div_le_iff₀' hx, h9, ← h8, ha]
          exact h10
      · obtain ⟨w, hw, h6⟩ := exists_le_padding (x.1 / 3)
        refine ⟨Real.log w, ?_⟩
        have h7 := div_nonneg hK (h5 (Real.log w)).le
        rw [Real.exp_log hw]
        linarith
    obtain ⟨r, hp, ha, hw⟩ := exists_monomial_mem (Equiv.swap 1 2) h4 hz (Real.exp_pos u)
    obtain ⟨r', hr'⟩ := hm.exists_eq_monomial hp
    rw [monomial_monomial, Equiv.swap_swap] at hr'
    obtain ⟨h6, h7, h8⟩ := rayPoint_spec (x := (c t, u)) hz
    rw [hm.coverSize_eq_of_norm_tube_eq h6 hp (h7.trans ha.symm) (h8.trans hw.symm), ← hw] at hu
    have h9 := (hm.coverSize_spec hp).1
    refine ⟨_, hp, ha, hm.coverMap_eq hh hc hp ha hx hx' hr' (div_nonneg hK h9.le) hu ?_⟩
    rw [(hm.coverSize_spec hp).2, h1, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h9.ne',
      ha, hc.symm_apply]
  · push Not at h4
    obtain ⟨j, hj⟩ := h4
    have h5 : 0 < K := hK.lt_of_ne' fun h5 => by
      rw [share_eq_re_coneMap, h2, h5] at hj
      norm_num at hj
    obtain ⟨p, hp, ha, hpx⟩ := h3 h5
    have h6 : (tube 0 p).2 = 0 := by
      by_contra h6
      exact hm.share_ne_zero hp h6 j (hpx ▸ hj)
    refine ⟨p, hp, ha, hm.coverMap_eq hh hc hp ha hx hx' (r := fun _ => 0) (hpx.trans
      monomial_refl.symm) hx.le ?_ ?_⟩
    · rw [h6, norm_zero, padding_eq_zero zero_le_one, mul_zero, add_zero]
    · rw [hpx, ← coneMap_fst]

end IsInnerMap

end FurtherProofs.SkeinTriangle
