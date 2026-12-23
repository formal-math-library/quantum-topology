import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.SidePush
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Charts about the handles of a filling after a change of the level

A chart about a handle of a filling stays one when its level is changed by an increasing
diffeomorphism of the line that keeps `-1`, `0` and `1`; the profile changes with it.
`exists_levelChange` gives such a diffeomorphism that is as flat as one likes in the middle.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_levelChange`
* `FurtherTheorems.ZeroSurgery.isHandleChart_comp_level`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- A diffeomorphism of the line with small constant slope in the middle that keeps `-1` and `1`
and has prescribed values at `-2` and `2`. -/
theorem exists_levelChange {a b : ℝ} (ha : a ∈ Ioo (-2 : ℝ) (-1)) (hb : b ∈ Ioo (1 : ℝ) 2) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∃ μ : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ μ ∧ (∀ t, 0 < deriv μ t) ∧
      StrictMono μ ∧ (∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), μ t = c * t) ∧
      μ (-2) = a ∧ μ (-1) = -1 ∧ μ 1 = 1 ∧ μ 2 = b := by
  refine ⟨min 1 (min (b - 1) (-1 - a)), lt_min one_pos (lt_min (by linarith [hb.1])
    (by linarith [ha.2])), fun c hc => ?_⟩
  have hc1 : c ≤ 1 := hc.2.trans (min_le_left _ _)
  have hcb : c ≤ b - 1 := hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hca : c ≤ -1 - a := hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set S := Real.smoothTransition
  have hS : Monotone S := Real.smoothTransition.monotone
  have hSd : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  -- the part that grows outside the middle
  set f : ℝ → ℝ := fun t => (1 - c) * S (2 * t - 1) + (b - 1 - c) * S (t - 1) -
    (1 - c) * S (-2 * t - 1) - (-1 - a - c) * S (-t - 1)
  have hf : Monotone f := fun s t hst => by
    have h1 := mul_le_mul_of_nonneg_left (hS (show 2 * s - 1 ≤ 2 * t - 1 by linarith))
      (sub_nonneg.2 hc1)
    have h2 := mul_le_mul_of_nonneg_left (hS (show s - 1 ≤ t - 1 by linarith))
      (sub_nonneg.2 hcb)
    have h3 := mul_le_mul_of_nonneg_left (hS (show -2 * t - 1 ≤ -2 * s - 1 by linarith))
      (sub_nonneg.2 hc1)
    have h4 := mul_le_mul_of_nonneg_left (hS (show -t - 1 ≤ -s - 1 by linarith))
      (sub_nonneg.2 hca)
    show f s ≤ f t
    simp only [f]
    linarith
  have hfd : ContDiff ℝ ∞ f := by
    have h (m k : ℝ) : ContDiff ℝ ∞ fun t : ℝ => S (m * t - k) :=
      hSd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have h1 := h 2 1
    have h2 := h 1 1
    have h3 := h (-2) 1
    have h4 := h (-1) 1
    simp only [one_mul, neg_mul] at h2 h4
    simp only [f]
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).sub
      (contDiff_const.mul h3)).sub (contDiff_const.mul h4)
  set μ : ℝ → ℝ := fun t => c * t + f t
  have hμd : ContDiff ℝ ∞ μ := (contDiff_const.mul contDiff_id).add hfd
  have hder : ∀ t, 0 < deriv μ t := fun t => by
    have h : HasDerivAt μ (c * 1 + deriv f t) t := ((hasDerivAt_id t).const_mul c).add
      ((hfd.differentiable (by simp)) t).hasDerivAt
    rw [h.deriv, mul_one]
    exact add_pos_of_pos_of_nonneg hc.1 hf.deriv_nonneg
  have hmono : StrictMono μ := strictMono_of_deriv_pos hder
  have hsurj : Surjective μ := by
    refine hμd.continuous.surjective ?_ ?_
    · exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht =>
        add_le_add le_rfl (hf ht)) (tendsto_atTop_add_const_right _ _
          (tendsto_id.const_mul_atTop hc.1))
    · exact tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun t ht =>
        add_le_add le_rfl (hf ht)) (tendsto_atBot_add_const_right _ _
          (tendsto_id.const_mul_atBot hc.1))
  have h0 : ∀ x : ℝ, x ≤ 0 → S x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos hx
  have h1 : ∀ x : ℝ, 1 ≤ x → S x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  refine ⟨(StrictMono.orderIsoOfSurjective μ hmono hsurj).toHomeomorph, hμd, hder, hmono,
    fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · show c * t + f t = c * t
    simp only [f]
    rw [h0 (2 * t - 1) (by linarith [ht.2]), h0 (t - 1) (by linarith [ht.2]),
      h0 (-2 * t - 1) (by linarith [ht.1]), h0 (-t - 1) (by linarith [ht.1])]
    ring
  · show c * (-2) + f (-2) = a
    simp only [f]
    rw [h0 (2 * (-2) - 1) (by norm_num), h0 (-2 - 1) (by norm_num),
      h1 (-2 * (-2) - 1) (by norm_num), h1 (-(-2) - 1) (by norm_num)]
    ring
  · show c * (-1) + f (-1) = -1
    simp only [f]
    rw [h0 (2 * (-1) - 1) (by norm_num), h0 (-1 - 1) (by norm_num),
      h1 (-2 * (-1) - 1) (by norm_num), h0 (-(-1) - 1) (by norm_num)]
    ring
  · show c * 1 + f 1 = 1
    simp only [f]
    rw [h1 (2 * 1 - 1) (by norm_num), h0 (1 - 1) (by norm_num),
      h0 (-2 * 1 - 1) (by norm_num), h0 (-1 - 1) (by norm_num)]
    ring
  · show c * 2 + f 2 = b
    simp only [f]
    rw [h1 (2 * 2 - 1) (by norm_num), h1 (2 - 1) (by norm_num),
      h0 (-2 * 2 - 1) (by norm_num), h0 (-2 - 1) (by norm_num)]
    ring

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

/-- The profile of a handle after a change of the level. -/
private theorem isHandleProfile_comp (h : IsHandleProfile τ) {μ : ℝ ≃ₜ ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hd : ∀ t, 0 < deriv μ t) (hmono : StrictMono μ)
    (h1 : μ 1 = 1) (h1' : μ (-1) = -1)
    (h2 : μ 2 ≤ 2 ∧ ∃ t ∈ Ioo (1 : ℝ) 2, τ (μ t) = 0)
    (h2' : -2 ≤ μ (-2) ∧ ∃ t ∈ Ioo (-2 : ℝ) (-1), τ (μ t) = 0) :
    IsHandleProfile fun t => τ (μ t) := by
  have hbox : ∀ t ∈ Ioo (-2 : ℝ) 2, μ t ∈ Ioo (-2 : ℝ) 2 := fun t ht =>
    ⟨h2'.1.trans_lt (hmono ht.1), (hmono ht.2).trans_le h2.1⟩
  refine
    { contDiffOn := h.contDiffOn.comp hμ.contDiffOn hbox
      one_lt := fun t ht => h.one_lt _ ⟨h1' ▸ hmono.monotone ht.1, h1 ▸ hmono.monotone ht.2⟩
      nonneg := fun t ht => h.nonneg _ (hbox t ht)
      deriv_neg := fun t ht ht1 hτ => ?_
      exists_ends := ?_ }
  · have hτd : DifferentiableAt ℝ τ (μ t) :=
      (h.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hbox t ht))).differentiableAt (by simp)
    have hder : deriv (fun t => τ (μ t)) t = deriv τ (μ t) * deriv μ t :=
      (hτd.hasDerivAt.comp t ((hμ.differentiable (by simp)) t).hasDerivAt).deriv
    rw [hder]
    rcases le_abs.1 ht1 with h' | h'
    · have hm : 1 ≤ μ t := h1 ▸ hmono.monotone h'
      have := h.deriv_neg _ (hbox t ht) (hm.trans (le_abs_self _)) hτ
      have hneg : deriv τ (μ t) < 0 := neg_of_mul_neg_right this (by linarith)
      exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos hneg (hd t))
    · have hm : μ t ≤ -1 := h1' ▸ hmono.monotone (show t ≤ -1 by linarith)
      have := h.deriv_neg _ (hbox t ht) (by rw [abs_of_nonpos (by linarith)]; linarith) hτ
      have hpos : 0 < deriv τ (μ t) := by
        by_contra hn
        exact absurd this (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (not_lt.1 hn)))
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hpos (hd t))
  · obtain ⟨a, ha, b, hb, hab⟩ := h.exists_ends
    obtain ⟨s, hs, hs0⟩ := h2.2
    obtain ⟨r, hr, hr0⟩ := h2'.2
    have hbs : b ≤ μ s := ((hab _ (hbox s ⟨by linarith [hs.1], hs.2⟩)).1 hs0).resolve_left
      fun h => by linarith [ha.2, h1 ▸ hmono hs.1]
    have har : μ r ≤ a := ((hab _ (hbox r ⟨hr.1, by linarith [hr.2]⟩)).1 hr0).resolve_right
      fun h => by linarith [hb.1, h1' ▸ hmono hr.2]
    have hμa : μ (μ.symm a) = a := μ.apply_symm_apply a
    have hμb : μ (μ.symm b) = b := μ.apply_symm_apply b
    refine ⟨μ.symm a, ⟨hr.1.trans_le (hmono.le_iff_le.1 (hμa.symm ▸ har)),
      hmono.lt_iff_lt.1 (by rw [hμa, h1']; exact ha.2)⟩, μ.symm b,
      ⟨hmono.lt_iff_lt.1 (by rw [hμb, h1]; exact hb.1),
        (hmono.le_iff_le.1 (hμb.symm ▸ hbs)).trans_lt hs.2⟩, fun t ht => ?_⟩
    rw [hab _ (hbox t ht), ← hmono.le_iff_le (a := t), hμa, ← hmono.le_iff_le (b := t), hμb]

/-- A chart about a handle read after a change of the level is a chart about the handle, with the
profile changed in the same way. -/
theorem isHandleChart_comp_level (h : IsHandleChart ι γ P Q x e τ) {μ : ℝ ≃ₜ ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hd : ∀ t, 0 < deriv μ t) (hmono : StrictMono μ) (h0 : μ 0 = 0)
    (h1 : μ 1 = 1) (h1' : μ (-1) = -1)
    (h2 : μ 2 ≤ 2 ∧ ∃ t ∈ Ioo (1 : ℝ) 2, τ (μ t) = 0)
    (h2' : -2 ≤ μ (-2) ∧ ∃ t ∈ Ioo (-2 : ℝ) (-1), τ (μ t) = 0) :
    IsHandleChart ι γ P Q x (fun p => e (p.1, μ p.2)) fun t => τ (μ t) := by
  let g : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, μ p.2)
  have hg : MapsTo g handleBox handleBox := fun p hp =>
    ⟨hp.1, h2'.1.trans_lt (hmono hp.2.1), (hmono hp.2.2).trans_le h2.1⟩
  have hgd : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hμ.comp contDiff_snd)
  have hopen : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hiff : ∀ t, (0 < μ t ↔ 0 < t) ∧ (μ t = 0 ↔ t = 0) := fun t =>
    ⟨by conv_lhs => rw [← h0, hmono.lt_iff_lt], by conv_lhs => rw [← h0, hmono.injective.eq_iff]⟩
  have hmid : ∀ t ∈ Ioo (-1 : ℝ) 1, μ t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨h1' ▸ hmono ht.1, h1 ▸ hmono ht.2⟩
  refine
    { contMDiffOn := h.contMDiffOn.comp hgd.contMDiff.contMDiffOn hg
      isOpenEmbedding := ?_
      bijective := fun p hp => ?_
      circle := ?_
      mem_side := fun p hp => h.mem_side (g p) (hg hp)
      sign_edge := fun p hp y hy hye =>
        ⟨(h.sign_edge (g p) (hg hp) y hy hye).1.trans (hiff p.2).1,
          (h.sign_edge (g p) (hg hp) y hy hye).2.trans (hiff p.2).2⟩
      axis := fun t ht => h.axis _ (hmid t ht)
      core := fun s hs => ?_
      isHandleProfile := isHandleProfile_comp h.isHandleProfile hμ hd hmono h1 h1' h2 h2'
      mem_filling := fun p hp => h.mem_filling (g p) (hg hp)
      sign_cap := fun p hp hp1 hp0 => ⟨(h.sign_cap (g p) (hg hp) hp1 hp0).1.trans (hiff p.2).1,
        (h.sign_cap (g p) (hg hp) hp1 hp0).2⟩ }
  · refine h.isOpenEmbedding.comp (IsOpenEmbedding.of_comp hg.restrict
      hopen.isOpenEmbedding_subtypeVal ?_)
    exact ((Homeomorph.refl ℂ).prodCongr μ).isOpenEmbedding.comp hopen.isOpenEmbedding_subtypeVal
  · set L := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      (deriv μ p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ)
    have hgF : HasFDerivAt g L p := hasFDerivAt_fst.prodMk
      (((hμ.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)
    have hL : Bijective L := by
      refine ⟨fun a b hab => ?_, fun b => ⟨(b.1, b.2 / deriv μ p.2), ?_⟩⟩
      · have h' : ((a.1, deriv μ p.2 * a.2) : ℂ × ℝ) = (b.1, deriv μ p.2 * b.2) := hab
        obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h'
        exact Prod.ext h1 (mul_left_cancel₀ (hd p.2).ne' h2)
      · exact Prod.ext rfl (mul_div_cancel₀ _ (hd p.2).ne')
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g p) := by
      rw [mfderiv_eq_fderiv, hgF.fderiv]
      exact hL
    have hc : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (g q)) p =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (g p)).comp (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g p) :=
      mfderiv_comp p ((h.contMDiffOn.contMDiffAt (hopen.mem_nhds (hg hp))).mdifferentiableAt
        (by simp)) (hgd.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    show Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (g q)) p)
    rw [hc]
    exact (h.bijective (g p) (hg hp)).comp hbij
  · rw [← h.circle]
    exact image_congr fun q hq => by
      obtain ⟨-, hq⟩ := hq
      show e (q.1, μ q.2) = e q
      rw [show q.2 = 0 from hq, h0, ← show q.2 = 0 from hq]
  · obtain ⟨q, hq, hqs⟩ := hs
    obtain ⟨V, hV, f, hf, hVf⟩ := h.core s ⟨g q, ⟨hq.1, hmid q.2 hq.2⟩, hqs⟩
    refine ⟨V, hV, fun r => μ.symm (f r), fun r hr t ht hrt => hmono.lt_iff_lt.1 ?_,
      fun r hr => ⟨⟨hmono.lt_iff_lt.1 ?_, hmono.lt_iff_lt.1 ?_⟩, ?_⟩⟩
    · rw [μ.apply_symm_apply, μ.apply_symm_apply]
      exact hf hr ht hrt
    · rw [μ.apply_symm_apply, h1']
      exact (hVf r hr).1.1
    · rw [μ.apply_symm_apply, h1]
      exact (hVf r hr).1.2
    · show γ r = e (0, μ (μ.symm (f r)))
      rw [μ.apply_symm_apply]
      exact (hVf r hr).2

end FurtherTheorems.ZeroSurgery

end
