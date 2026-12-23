/-
The chart of a handle after a change of the level.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Changing the level in the chart of a handle

A chart about a handle of a filling stays one if its level is changed by an increasing map that
keeps `-1`, `0` and `1` and reaches beyond the ends of the profile.  There is such a change that
scales the middle by a small factor and ends at given levels.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_levelChange`
* `FurtherTheorems.ZeroSurgery.isHandleChart_comp_level`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- One half of a change of the level: zero in the middle, one at one. -/
private def levelRise (c t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 3 / 5) * (5 / 2)) + c * Real.smoothTransition (t - 1)

private theorem levelRise_of_le (c : ℝ) {t : ℝ} (ht : t ≤ 3 / 5) : levelRise c t = 0 := by
  rw [levelRise, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private theorem levelRise_one (c : ℝ) : levelRise c 1 = 1 := by
  rw [levelRise, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero, add_zero]

private theorem levelRise_two (c : ℝ) : levelRise c 2 = 1 + c := by
  rw [levelRise, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

private theorem contDiff_levelRise (c : ℝ) : ContDiff ℝ ∞ (levelRise c) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private theorem monotone_levelRise {c : ℝ} (hc : 0 ≤ c) : Monotone (levelRise c) := fun s t h =>
  add_le_add (Real.smoothTransition.monotone (by linarith))
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) hc)

/-- An increasing change of the level that scales the middle, keeps `-1` and `1` and takes `-2` and
`2` to given levels. -/
theorem exists_levelChange {l a b : ℝ} (hl : 0 < l) (ha : l < -a - 1) (hb : l < b - 1)
    (hb2 : b ≤ 2) :
    ∃ s : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ s ∧ (∀ t, 0 < deriv s t) ∧ StrictMono s ∧
      (∀ t, |t| ≤ 3 / 5 → s t = l * t) ∧ s 1 = 1 ∧ s (-1) = -1 ∧ s 2 = b ∧ s (-2) = a := by
  have hl1 : 0 < 1 - l := by linarith
  set c := (b - 2 * l) / (1 - l) - 1
  set d := (-a - 2 * l) / (1 - l) - 1
  have hc : 0 ≤ c := sub_nonneg.2 ((one_le_div hl1).2 (by linarith))
  have hd : 0 ≤ d := sub_nonneg.2 ((one_le_div hl1).2 (by linarith))
  set s : ℝ → ℝ := fun t => l * t + (1 - l) * (levelRise c t - levelRise d (-t))
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul contDiff_id).add (contDiff_const.mul
    ((contDiff_levelRise c).sub ((contDiff_levelRise d).comp contDiff_neg)))
  have hm : Monotone fun t => (1 - l) * (levelRise c t - levelRise d (-t)) := fun x y h =>
    mul_le_mul_of_nonneg_left (sub_le_sub (monotone_levelRise hc h)
      (monotone_levelRise hd (neg_le_neg h))) hl1.le
  have hpos (t : ℝ) : 0 < deriv s t := by
    have h1 : HasDerivAt (fun t => l * t) l t := by simpa using (hasDerivAt_id t).const_mul l
    have h2 : DifferentiableAt ℝ (fun t => (1 - l) * (levelRise c t - levelRise d (-t))) t :=
      ((contDiff_const.mul ((contDiff_levelRise c).sub
        ((contDiff_levelRise d).comp contDiff_neg))).differentiable (by simp)) t
    have h3 : HasDerivAt s _ t := h1.add h2.hasDerivAt
    rw [h3.deriv]
    exact add_pos_of_pos_of_nonneg hl hm.deriv_nonneg
  have hmono : StrictMono s := strictMono_of_deriv_pos hpos
  have hge (t : ℝ) (ht : 0 ≤ t) : l * t ≤ s t := by
    have := hm ht
    simp only [neg_zero, levelRise_of_le _ (show (0 : ℝ) ≤ 3 / 5 by norm_num), sub_self,
      mul_zero] at this
    simp only [s]
    linarith
  have hle (t : ℝ) (ht : t ≤ 0) : s t ≤ l * t := by
    have := hm ht
    simp only [neg_zero, levelRise_of_le _ (show (0 : ℝ) ≤ 3 / 5 by norm_num), sub_self,
      mul_zero] at this
    simp only [s]
    linarith
  have hsurj : Surjective s := hs.continuous.surjective
    (tendsto_atTop_mono' _ (eventually_atTop.2 ⟨0, hge⟩) (tendsto_id.const_mul_atTop hl))
    (tendsto_atBot_mono' _ (eventually_atBot.2 ⟨0, hle⟩) (tendsto_id.const_mul_atBot hl))
  refine ⟨(StrictMono.orderIsoOfSurjective s hmono hsurj).toHomeomorph, hs, hpos, hmono,
    fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show s t = _
    simp only [s, levelRise_of_le _ h2, levelRise_of_le _ (neg_le.1 h1), sub_self, mul_zero,
      add_zero]
  · show s 1 = _
    simp only [s, levelRise_one, levelRise_of_le _ (show (-1 : ℝ) ≤ 3 / 5 by norm_num)]
    ring
  · show s (-1) = _
    simp only [s, neg_neg, levelRise_one, levelRise_of_le _ (show (-1 : ℝ) ≤ 3 / 5 by norm_num)]
    ring
  · show s 2 = _
    simp only [s, levelRise_two, levelRise_of_le _ (show (-2 : ℝ) ≤ 3 / 5 by norm_num), c]
    field_simp
    ring
  · show s (-2) = _
    simp only [s, neg_neg, levelRise_two, levelRise_of_le _ (show (-2 : ℝ) ≤ 3 / 5 by norm_num), d]
    field_simp
    ring

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- The profile of a handle after an increasing change of the level that keeps `-1` and `1` and
reaches beyond the ends of the profile. -/
private theorem isHandleProfile_comp {τ : ℝ → ℝ} (h : IsHandleProfile τ) {s : ℝ ≃ₜ ℝ}
    (hs : ContDiff ℝ ∞ s) (hd : ∀ t, 0 < deriv s t) (hmono : StrictMono s) (h1 : s 1 = 1)
    (h1' : s (-1) = -1) (h2 : s 2 ≤ 2) (h2' : -2 ≤ s (-2)) {a b : ℝ} (ha : a ∈ Ioo (s (-2)) (-1))
    (hb : b ∈ Ioo 1 (s 2)) (hab : ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a ∨ b ≤ t) :
    IsHandleProfile (τ ∘ s) := by
  have hbox {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : s t ∈ Ioo (-2 : ℝ) 2 :=
    ⟨h2'.trans_lt (hmono ht.1), (hmono ht.2).trans_le h2⟩
  refine ⟨h.contDiffOn.comp hs.contDiffOn fun t ht => hbox ht, fun t ht => h.one_lt _ ?_,
    fun t ht => h.nonneg _ (hbox ht), fun t ht ht1 ht0 => ?_, s.symm a, ?_, s.symm b, ?_,
    fun t ht => ?_⟩
  · exact ⟨h1' ▸ hmono.monotone ht.1, h1 ▸ hmono.monotone ht.2⟩
  · have hder : deriv (τ ∘ s) t = deriv τ (s t) * deriv s t :=
      (((h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hbox ht))).differentiableAt
        (by simp)).hasDerivAt.comp t ((hs.differentiable (by simp)) t).hasDerivAt).deriv
    rw [hder, ← mul_assoc]
    refine mul_neg_of_neg_of_pos ?_ (hd t)
    obtain ht1 | ht1 := le_abs.1 ht1
    · have hst : 1 ≤ s t := h1 ▸ hmono.monotone ht1
      exact mul_neg_of_pos_of_neg (by linarith) (neg_of_mul_neg_right
        (h.deriv_neg _ (hbox ht) (hst.trans (le_abs_self _)) ht0) (by linarith))
    · have hst : s t ≤ -1 := h1' ▸ hmono.monotone (by linarith)
      exact mul_neg_of_neg_of_pos (by linarith) (pos_of_mul_neg_right
        (h.deriv_neg _ (hbox ht) (le_abs.2 (.inr (by linarith))) ht0) (by linarith))
  · constructor
    · rw [← hmono.lt_iff_lt, s.apply_symm_apply]
      exact ha.1
    · rw [← hmono.lt_iff_lt, s.apply_symm_apply, h1']
      exact ha.2
  · constructor
    · rw [← hmono.lt_iff_lt, s.apply_symm_apply, h1]
      exact hb.1
    · rw [← hmono.lt_iff_lt, s.apply_symm_apply]
      exact hb.2
  · rw [comp_apply, hab _ (hbox ht), ← hmono.le_iff_le (b := s.symm a),
      ← hmono.le_iff_le (a := s.symm b), s.apply_symm_apply, s.apply_symm_apply]

/-- The chart of a handle after an increasing change of the level that keeps `-1`, `0` and `1` and
reaches beyond the ends of the profile. -/
theorem isHandleChart_comp_level {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}
    (h : IsHandleChart ι γ P Q x e τ) {s : ℝ ≃ₜ ℝ} (hs : ContDiff ℝ ∞ s)
    (hd : ∀ t, 0 < deriv s t) (hmono : StrictMono s) (h0 : s 0 = 0) (h1 : s 1 = 1)
    (h1' : s (-1) = -1) (h2 : s 2 ≤ 2) (h2' : -2 ≤ s (-2)) {a b : ℝ} (ha : a ∈ Ioo (s (-2)) (-1))
    (hb : b ∈ Ioo 1 (s 2)) (hab : ∀ t ∈ Ioo (-2 : ℝ) 2, τ t = 0 ↔ t ≤ a ∨ b ≤ t) :
    IsHandleChart ι γ P Q x (fun p => e (p.1, s p.2)) (τ ∘ s) := by
  let g : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr s
  have hbox : handleBox ⊆ g ⁻¹' handleBox := fun p hp =>
    ⟨hp.1, h2'.trans_lt (hmono hp.2.1), (hmono hp.2.2).trans_le h2⟩
  have hpos (t : ℝ) : (0 < s t ↔ 0 < t) ∧ (s t = 0 ↔ t = 0) :=
    ⟨by conv_lhs => rw [← h0, hmono.lt_iff_lt], by conv_lhs => rw [← h0, s.injective.eq_iff]⟩
  have hopen : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hgs : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hs.comp contDiff_snd)
  exact
    { contMDiffOn := h.contMDiffOn.comp hgs.contMDiff.contMDiffOn hbox
      isOpenEmbedding := (h.isOpenEmbedding.comp
        (g.isOpenEmbedding.restrictPreimage handleBox)).comp
          (IsOpenEmbedding.inclusion hbox (hopen.preimage continuous_subtype_val))
      bijective := fun p hp => by
        have hg : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
            (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hd p.2).ne')) :
              ℂ × ℝ →L[ℝ] ℂ × ℝ) p := by
          have := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap p
            ((hs.differentiable (by simp)) p.2).hasDerivAt.hasFDerivAt
          exact this.congr_fderiv (by ext <;> simp)
        have hc := mfderiv_comp p ((h.contMDiffOn.contMDiffAt
          (hopen.mem_nhds (hbox hp))).mdifferentiableAt (by simp))
            (hgs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv, hg.fderiv] at hc
        exact hc ▸ (h.bijective _ (hbox hp)).comp (ContinuousLinearEquiv.bijective _)
      circle := by
        rw [← h.circle]
        refine image_congr ?_
        rintro ⟨w, t⟩ ⟨-, rfl⟩
        simp only [h0]
      mem_side := fun p hp => h.mem_side _ (hbox hp)
      sign_edge := fun p hp y hy hye =>
        ⟨(h.sign_edge _ (hbox hp) y hy hye).1.trans (hpos p.2).1,
          (h.sign_edge _ (hbox hp) y hy hye).2.trans (hpos p.2).2⟩
      axis := fun t ht => h.axis _ ⟨h1' ▸ hmono ht.1, h1 ▸ hmono ht.2⟩
      core := fun r hr => by
        obtain ⟨p, hp, hpr⟩ := hr
        obtain ⟨V, hV, f, hf, hfV⟩ := h.core r
          ⟨(p.1, s p.2), ⟨hp.1, h1' ▸ hmono hp.2.1, h1 ▸ hmono hp.2.2⟩, hpr⟩
        refine ⟨V, hV, s.symm ∘ f, fun u hu v hv huv => ?_, fun u hu => ⟨⟨?_, ?_⟩, ?_⟩⟩
        · rw [← hmono.lt_iff_lt]
          simpa using hf hu hv huv
        · rw [← hmono.lt_iff_lt, h1']
          simpa using (hfV u hu).1.1
        · rw [← hmono.lt_iff_lt, h1]
          simpa using (hfV u hu).1.2
        · simpa using (hfV u hu).2
      isHandleProfile := isHandleProfile_comp h.isHandleProfile hs hd hmono h1 h1' h2 h2' ha hb hab
      mem_filling := fun p hp => h.mem_filling _ (hbox hp)
      sign_cap := fun p hp hp1 hp0 =>
        ⟨(h.sign_cap _ (hbox hp) hp1 hp0).1.trans (hpos p.2).1,
          (h.sign_cap _ (hbox hp) hp1 hp0).2⟩ }

end FurtherTheorems.ZeroSurgery

end
