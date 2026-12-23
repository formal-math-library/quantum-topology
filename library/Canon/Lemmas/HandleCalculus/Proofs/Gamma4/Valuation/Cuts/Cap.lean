/-
The tangencies of the upper ball of a cut: those of the ball and the apex of the cap.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Sheets
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Tangency

/-!
# Tangencies of a capped side

On the upper side the upper ball has the tangencies of the ball, with signs differing by one
factor. On the cap it is horizontal at most at the apex, and the sign there is fixed by that
factor and by the side of the wall on which the ball lies.

## Main results

* `HandleCalculus.Gamma4.IsHalf.outer_sign`
* `HandleCalculus.Gamma4.IsHalf.exists_factor`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capBelow capProfile cutBox)

/-- The function of the cap is smooth. -/
theorem contDiff_capFun :
    ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - capProfile (2 - q.2) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).sub
    (Canon.Alexander.contDiff_capProfile.comp (contDiff_const.sub contDiff_snd))

/-- The differential of the function of the cap. -/
theorem fderiv_capFun_apply (p v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - capProfile (2 - q.2)) p v =
      2 * inner ℝ p.1 v.1 + deriv capProfile (2 - p.2) * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have h2 := ((Canon.Alexander.contDiff_capProfile.differentiable (by simp)
    (2 - p.2)).hasDerivAt).comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_sub 2)
  have h : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - capProfile (2 - q.2)) _ p := h1.sub h2
  rw [h.fderiv]
  simp
  ring

namespace IsHalf

variable {A : Finset ℝ} {B B₂ : Set (ℂ × ℝ)} {κ : ℝ} {P Q : Set (ℂ × ℝ)}
  {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The differential of a marking at the wall point of height three. -/
theorem fderiv_wallPoint (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) (v : ℂ × ℝ) :
    fderiv ℝ (ballFun φ) (1, 3) v = fderiv ℝ (ballFun φ) (1, 3) (1, 0) * v.1.re := by
  have h0 : ∀ᶠ p in 𝓝 ((1 : ℂ), (3 : ℝ)),
      ‖p.1‖ ^ 2 - capProfile (2 - p.2) = 0 → ballFun φ p = 0 := by
    filter_upwards [(continuousAt_snd (p := ((1 : ℂ), (3 : ℝ)))).preimage_mem_nhds
      (Ioo_mem_nhds (show (2 : ℝ) < ((1 : ℂ), (3 : ℝ)).2 by norm_num)
        (show ((1 : ℂ), (3 : ℝ)).2 < 5 by norm_num))] with p hp h'
    have hm : p ∈ frontier B := h.cylinder_subset ⟨?_, by linarith [hp.1], hp.2.le⟩
    · rwa [← hφ, frontier_image_unitBall] at hm
    rw [sub_eq_zero, Canon.Alexander.capProfile_of_nonpos (by linarith [hp.1]),
      sq_eq_one_iff] at h'
    exact h'.resolve_right fun h'' => by linarith [norm_nonneg p.1]
  have he := fderiv_mul_comm_of_zeros contDiff_capFun.continuous
    (contDiff_capFun.differentiable (by simp) _)
    ((contDiff_ballFun φ).differentiable (by simp) _)
    (by norm_num [Canon.Alexander.capProfile_of_nonpos]) h0 v (1, 0)
  have hd : deriv capProfile (2 - ((1 : ℂ), (3 : ℝ)).2) = 0 := by
    have e : capProfile =ᶠ[𝓝 (2 - ((1 : ℂ), (3 : ℝ)).2)] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show (2 : ℝ) - ((1 : ℂ), (3 : ℝ)).2 < 0 by norm_num)] with t ht
      exact Canon.Alexander.capProfile_of_nonpos (le_of_lt ht)
    rw [e.deriv_eq, deriv_const]
  rw [fderiv_capFun_apply, fderiv_capFun_apply, hd] at he
  simp only [Complex.inner, mul_zero, add_zero] at he
  simp at he
  linarith

/-- The radial derivative at the wall point of height three does not vanish. -/
theorem radial_ne_zero (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) :
    fderiv ℝ (ballFun φ) (1, 3) (1, 0) ≠ 0 := fun h0 => by
  refine fderiv_ballFun_ne_zero φ (x := (1, 3)) ?_ (ContinuousLinearMap.ext fun v => ?_)
  · have : ((1 : ℂ), (3 : ℝ)) ∈ frontier B := h.cylinder_subset ⟨by simp, by norm_num⟩
    rwa [← hφ, frontier_image_unitBall] at this
  · rw [h.fderiv_wallPoint hφ, h0, zero_mul]; rfl

/-- Just outside the wall the function has the sign of the radial derivative. -/
theorem outer_sign (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) {p : ℂ × ℝ}
    (h1 : 1 < ‖p.1‖) (h2 : ‖p.1‖ < 1 + κ) (h3 : p.2 ∈ Ioo (-5 : ℝ) 5) :
    0 < fderiv ℝ (ballFun φ) (1, 3) (1, 0) * ballFun φ p := by
  set e := fderiv ℝ (ballFun φ) (1, 3) (1, 0)
  set Y := {p : ℂ × ℝ | 1 < ‖p.1‖ ∧ ‖p.1‖ < 1 + κ ∧ p.2 ∈ Ioo (-5 : ℝ) 5}
  obtain ⟨σ, -, hσ⟩ := exists_sign (contDiff_ballFun φ).continuous
    (isPreconnected_annulus (r := 1 + κ) (Ioo (-5 : ℝ) 5) (convex_Ioo _ _))
    (fun q (hq : q ∈ Y) h0 => by
      have hm : q ∈ frontier B := by rw [← hφ, frontier_image_unitBall]; exact h0
      linarith [h.mem_box hm hq.2.1.le (Ioo_subset_Icc_self hq.2.2), hq.1])
  have he := h.radial_ne_zero hφ
  have h0 : ballFun φ (1, 3) = 0 := by
    have : ((1 : ℂ), (3 : ℝ)) ∈ frontier B := h.cylinder_subset ⟨by simp, by norm_num⟩
    rwa [← hφ, frontier_image_unitBall] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -(e * ballFun φ (((1 : ℂ), (3 : ℝ)) + t • ((1 : ℂ), (0 : ℝ)))) < 0 :=
    eventually_neg_of_fderiv_neg (F := fun q => -(e * ballFun φ q))
      (((contDiff_ballFun φ).differentiable (by simp) _).const_mul e).neg (by simp [h0]) (by
        rw [fderiv_fun_neg, fderiv_const_mul ((contDiff_ballFun φ).differentiable (by simp) _)]
        simp only [neg_apply, smul_apply, smul_eq_mul, neg_lt_zero]
        exact mul_self_pos.2 he)
  obtain ⟨t, ht, ht0, htκ⟩ := (hev.and (Ioo_mem_nhdsGT h.pos)).exists
  have hmem : (((1 : ℂ), (3 : ℝ)) + t • ((1 : ℂ), (0 : ℝ))) ∈ Y := by
    have e1 : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    simp only [Y, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.real_smul, mul_one, e1]
    norm_num
    exact ⟨ht0, htκ⟩
  nlinarith [hσ _ hmem, hσ p ⟨h1, h2, h3⟩]

/-- **The tangencies of the upper ball.** -/
theorem exists_factor (h : IsHalf A B B₂ κ P Q) (hφ : φ '' unitBall = B) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (∀ y ∈ P, ∀ τ, IsTangency B₂ y τ → IsTangency B y (ε * τ)) ∧
      ∀ y ∈ capBelow 2, ∀ τ, IsTangency B₂ y τ →
        y = (0, 1) ∧ τ * (ε * fderiv ℝ (ballFun φ) (1, 3) (1, 0)) < 0 := by
  obtain ⟨ψ, -, hψ⟩ := h.isBall₂
  set e := fderiv ℝ (ballFun φ) (1, 3) (1, 0)
  have hB : frontier B = {p | ballFun φ p = 0} := by rw [← hφ, frontier_image_unitBall]
  have hB₂ : frontier B₂ = {p | ballFun ψ p = 0} := by rw [← hψ, frontier_image_unitBall]
  have hP : ∀ y ∈ P, ballFun φ y = 0 ∧ ballFun ψ y = 0 := fun y hy =>
    ⟨hB.subset (h.upper_subset hy).1, hB₂.subset (h.upper_subset hy).2⟩
  -- on the upper side
  have hdense : P ⊆ closure (P \ cylinder (Icc 2 2)) := fun y hy => by
    by_cases hr : y ∈ cylinder (Icc 2 2)
    · refine mem_closure_of_tendsto
        (f := fun t : ℝ => (y.1, y.2 + t)) (b := 𝓝[>] 0) ?_ ?_
      · exact ((continuous_const.prodMk (continuous_const.add continuous_id)).tendsto'
          (0 : ℝ) y (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ⟨(h.upper_inter_box.symm.subset (show (y.1, y.2 + t) ∈ cylinder (Icc 2 5) from
            ⟨hr.1, by linarith [hr.2.1, ht.1], by linarith [hr.2.2, ht.2]⟩)).1, fun hh => by
                linarith [hh.2.2, hr.2.1, ht.1]⟩
    · exact subset_closure ⟨hy, hr⟩
  have hagree : ∀ y ∈ P \ cylinder (Icc 2 2), ∀ᶠ p in 𝓝 y,
      ballFun φ p = 0 → ballFun ψ p = 0 := by
    rintro y ⟨hy, hyr⟩
    have hout : y ∉ cylinder (Icc (-2) 2) ∪ Q := by
      rintro (hm | hm)
      · exact hyr ⟨hm.1, (h.mem_upper_box hy (by rw [hm.1]; linarith [h.pos])
          ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩).2.1, hm.2.2⟩
      · exact disjoint_left.1 h.disjoint hy hm
    filter_upwards [((isCompact_cylinder _ _).isClosed.union
      h.isClosed_lower).isOpen_compl.mem_nhds hout] with p hp hp0
    refine hB₂.subset (h.upper_subset ?_).2
    exact ((union_assoc _ _ _).subset (h.frontier_eq.subset (hB.symm.subset hp0))).resolve_right hp
  obtain ⟨ε, hε, hεP⟩ := exists_sign_of_agree (contDiff_ballFun φ) (contDiff_ballFun ψ)
    h.isPreconnected_upper hdense (fun y hy => fderiv_ballFun_ne_zero φ (hP y hy).1)
    (fun y hy => fderiv_ballFun_ne_zero ψ (hP y hy).2) (fun y hy => (hP y hy.1).1) hagree
  refine ⟨ε, hε, fun y hy τ hτ => ?_, ?_⟩
  · obtain ⟨l, hl, el⟩ := hεP y hy
    rw [← hφ]
    exact (isTangency_iff_of_smul (hP y hy).1 (hP y hy).2 hl el).1 (hψ.symm ▸ hτ)
  -- on the cap
  set W := capBelow 2 ∪ cylinder (Ico 2 5)
  have hW : IsPreconnected W :=
    IsPreconnected.union rimPoint h.rimPoint_mem.2.1 ⟨by simp [rimPoint], by norm_num [rimPoint]⟩
      isPreconnected_capBelow
      (isConnected_cylinder (convex_Ico _ _) (nonempty_Ico.2 (by norm_num))).isPreconnected
  have hWg : ∀ y ∈ W, ‖y.1‖ ^ 2 - capProfile (2 - y.2) = 0 := fun y hy => sub_eq_zero.2
    (mem_capBelow_or_cylinder_iff.1 (hy.imp_right fun h' => ⟨h'.1, mem_Ici.2 h'.2.1⟩))
  have hWbox : ∀ y ∈ W, ‖y.1‖ ≤ 1 ∧ 1 ≤ y.2 ∧ y.2 < 5 := fun y hy => by
    rcases hy with hy | hy
    · obtain ⟨hz, hn⟩ := Canon.Alexander.mem_capBelow_bounds hy
      norm_num at hz
      exact ⟨hn, hz.1, by linarith [hz.2]⟩
    · exact ⟨hy.1.le, by linarith [hy.2.1], hy.2.2⟩
  have hfr₂ : ∀ q : ℂ × ℝ, ‖q.1‖ < 1 + κ → q.2 ∈ Ioo (-5 : ℝ) 5 →
      ‖q.1‖ ^ 2 - capProfile (2 - q.2) = 0 → ballFun ψ q = 0 := fun q h1 h2 h3 => by
    refine hB₂.subset (h.frontier_eq₂ ▸ ?_)
    exact ((mem_capBelow_or_cylinder_iff.2 (sub_eq_zero.1 h3)).imp_right fun h' =>
      (h.upper_inter_box.symm.subset ⟨h'.1, h'.2, h2.2.le⟩).1).symm
  obtain ⟨ε', -, hε'W⟩ := exists_sign_of_agree contDiff_capFun (contDiff_ballFun ψ) hW
    subset_closure
    (fun y hy => fderiv_capFun_ne_zero (sub_eq_zero.1 (hWg y hy)))
    (fun y hy => fderiv_ballFun_ne_zero ψ (hfr₂ y (by linarith [(hWbox y hy).1, h.pos])
      ⟨by linarith [(hWbox y hy).2.1], (hWbox y hy).2.2⟩ (hWg y hy))) hWg fun y hy => by
      filter_upwards [((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)).mem_nhds
        (show y ∈ {q : ℂ × ℝ | ‖q.1‖ < 1 + κ} ∩ Prod.snd ⁻¹' Ioo (-5) 5 from
          ⟨show ‖y.1‖ < 1 + κ by linarith [(hWbox y hy).1, h.pos],
            by linarith [(hWbox y hy).2.1], (hWbox y hy).2.2⟩)] with q hq
      exact hfr₂ q hq.1 hq.2
  intro y hy τ hτ
  obtain ⟨m, hm, em⟩ := hε'W y (Or.inl hy)
  have h3W : ((1 : ℂ), (3 : ℝ)) ∈ cylinder (Ico 2 5) := ⟨by simp, by norm_num⟩
  have h3P : ((1 : ℂ), (3 : ℝ)) ∈ P :=
    (h.upper_inter_box.symm.subset ⟨by simp, by norm_num⟩).1
  obtain ⟨l, hl, el⟩ := hεP _ h3P
  obtain ⟨m', hm', em'⟩ := hε'W _ (Or.inr h3W)
  have hrel : l * e = m' * 2 := by
    have := (DFunLike.congr_fun el ((1 : ℂ), (0 : ℝ))).symm.trans
      (DFunLike.congr_fun em' ((1 : ℂ), (0 : ℝ)))
    simpa [fderiv_capFun_apply, Complex.inner] using this
  rw [← hψ, isTangency_image_iff] at hτ
  obtain ⟨-, hh, hτ⟩ := hτ
  rw [em] at hh hτ
  simp only [smul_apply, smul_eq_mul, fderiv_capFun_apply] at hh hτ
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hm.ne'
  have hy0 : y.1 = 0 := by
    have := hh y.1
    simpa [hm0] using this
  have hy1 : y.2 = 1 := by
    have h' := hy.2
    rw [hy0, norm_zero, zero_pow two_ne_zero, Canon.Alexander.capProfile_eq_mul, eq_comm,
      mul_eq_zero, or_iff_left (Canon.Alexander.capFactor_pos _).ne'] at h'
    linarith
  refine ⟨Prod.ext hy0 hy1, ?_⟩
  have hD := Canon.Alexander.deriv_capProfile_neg (show (0 : ℝ) < 2 - y.2 by rw [hy1]; norm_num)
  simp [hy0] at hτ
  set D := deriv capProfile (2 - y.2)
  have h1 : τ * m < 0 := by
    by_contra! hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hD.le]
  have h2 : 0 < m * m' := by
    have := mul_pos hm hm'
    rw [show ε' * m * (ε' * m') = ε' ^ 2 * (m * m') by ring] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have h3 : 0 < ε * e * m' := by
    have h4 : 0 < ε * l * (e * e) := mul_pos hl (mul_self_pos.2 (h.radial_ne_zero hφ))
    rw [show ε * l * (e * e) = ε * e * (l * e) by ring, hrel] at h4
    linarith
  by_contra! hc
  have h5 : τ * m * (m * m') < 0 := mul_neg_of_neg_of_pos h1 h2
  have h6 : 0 ≤ τ * (ε * e) * (m ^ 2 * (ε * e * m')) := by positivity
  rw [show τ * (ε * e) * (m ^ 2 * (ε * e * m')) = (ε * e) ^ 2 * (τ * m * (m * m')) by ring] at h6
  have h7 : 0 < (ε * e) ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul h3.ne')
  nlinarith

end IsHalf

end HandleCalculus.Gamma4

end
