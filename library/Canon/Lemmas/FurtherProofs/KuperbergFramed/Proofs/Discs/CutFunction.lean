/-
A handlebody which is cut along a disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# A handlebody cut along a disc

The side `0 ≤ κ` of a surface is a solid cylinder in the chart of a disc.  This file cuts it along a
thin neck around the disc: what is left is the side `0 ≤ k` of another surface, which has two caps
next to the disc.

## Main results

* `exists_cutFunction`: the function `k`.
-/

open Set Filter Metric Function Canon.Chartwise
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {ε : ℝ} {q : ℂ × ℝ}

/-- The model of the cut is smooth. -/
theorem contDiff_capHeight_sub (hε : 0 < ε) :
    ContDiff ℝ ∞ fun q : ℂ × ℝ => capHeight ε q.2 - ‖q.1‖ ^ 2 :=
  ((contDiff_capHeight hε).comp contDiff_snd).sub ((contDiff_norm_sq ℝ).comp contDiff_fst)

/-- The model of the cut has regular zeros. -/
theorem fderiv_capHeight_sub_ne_zero (hε : 0 < ε) (hq : capHeight ε q.2 - ‖q.1‖ ^ 2 = 0) :
    fderiv ℝ (fun q : ℂ × ℝ => capHeight ε q.2 - ‖q.1‖ ^ 2) q ≠ 0 := fun hd => by
  have hh := ((contDiff_capHeight_sub hε).differentiable (by simp) q).hasFDerivAt
  rw [hd] at hh
  by_cases hw : q.1 = 0
  · have h0 : capHeight ε q.2 = 0 := by simpa [hw] using hq
    have h1 : ε / 2 < |q.2| := not_le.1 fun h => by simp [capHeight_of_le hε h] at h0
    have h2 : |q.2| < ε := not_le.1 fun h => by simp [capHeight_of_ge hε h] at h0
    have h3 : HasDerivAt (capHeight ε) 0 q.2 := by
      have hl : HasDerivAt (fun u : ℝ => ((q.1, u) : ℂ × ℝ)) (0, 1) q.2 :=
        HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)
      have h := hh.comp_hasDerivAt_of_eq q.2 hl (by simp)
      refine (h.add_const (‖q.1‖ ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp
    have h4 : deriv (capHeight ε) |q.2| = 0 := by
      rcases abs_choice q.2 with h | h
      · rw [h, h3.deriv]
      · rw [h]
        have h5 := HasDerivAt.scomp (-q.2) (by simpa using h3) (hasDerivAt_neg (-q.2))
        rw [smul_zero] at h5
        exact (h5.congr_of_eventuallyEq
          (Eventually.of_forall fun s => (capHeight_neg ε s).symm)).deriv
    exact (deriv_capHeight_pos h1 h2).ne' h4
  · have h1 : HasDerivAt (fun s : ℝ => capHeight ε q.2 - ‖s • q.1‖ ^ 2) (-(2 * ‖q.1‖ ^ 2)) 1 := by
      have h := (((hasDerivAt_id' (1 : ℝ)).smul_const q.1).norm_sq).const_sub (capHeight ε q.2)
      simp only [one_smul, real_inner_self_eq_norm_sq] at h
      exact h
    have hl : HasDerivAt (fun s : ℝ => ((s • q.1, q.2) : ℂ × ℝ)) ((1 : ℝ) • q.1, 0) 1 :=
      HasDerivAt.prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const q.1) (hasDerivAt_const (1 : ℝ) q.2)
    have h2 := hh.comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
    have h0 := h1.unique h2
    simp [hw] at h0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : M → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- Outside the neck the model has the signs of the function. -/
theorem sign_eq_sign_capHeight_sub (he : IsMeridianChart κ e) (hε : 0 < ε) (hq : q ∈ e.source)
    (hS : q ∉ closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) :
    SignType.sign (κ (e q)) = SignType.sign (capHeight ε q.2 - ‖q.1‖ ^ 2) := by
  have h0 := norm_nonneg q.1
  have key : (0 < capHeight ε q.2 - ‖q.1‖ ^ 2 ↔ ‖q.1‖ < 1) ∧
      (capHeight ε q.2 - ‖q.1‖ ^ 2 = 0 ↔ ‖q.1‖ = 1) := by
    by_cases h : ε ≤ |q.2|
    · rw [capHeight_of_ge hε h]
      constructor <;> constructor <;> intro h1 <;> nlinarith
    · have h1 : 1 < ‖q.1‖ := not_le.1 fun h2 =>
        hS ⟨mem_closedBall_zero_iff.2 h2, abs_le.1 (not_le.1 h).le⟩
      have h2 := capHeight_le_one ε q.2
      constructor <;> constructor <;> intro h3 <;> nlinarith
  have h1 := he.pos_iff q hq
  have h2 := he.eq_zero_iff q hq
  rcases lt_trichotomy ‖q.1‖ 1 with h | h | h
  · rw [sign_pos (h1.2 h), sign_pos (key.1.2 h)]
  · rw [h2.2 h, key.2.2 h]
  · rw [sign_neg, sign_neg]
    · exact lt_of_le_of_ne (not_lt.1 fun h3 => h.not_gt (key.1.1 h3)) fun h3 => h.ne' (key.2.1 h3)
    · exact lt_of_le_of_ne (not_lt.1 fun h3 => h.not_gt (h1.1 h3)) fun h3 => h.ne' (h2.1 h3)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **A handlebody cut along a disc.** The side `0 ≤ κ` of a surface without a thin neck around the
disc is the side `0 ≤ k` of another surface. -/
theorem exists_cutFunction (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ)
    (hreg : ∀ p, κ p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) κ p ≠ 0) (he : IsMeridianChart κ e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) ∧
      (∀ p ∉ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε), SignType.sign (k p) = SignType.sign (κ p)) ∧
      ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (closedBall 0 1 ×ˢ Icc (-ε) ε),
        q ∈ e.source ∧ k (e q) = capHeight ε q.2 - ‖q.1‖ ^ 2 := by
  obtain ⟨τ, hτ, hτe⟩ := exists_prod_Icc_subset (isCompact_closedBall (0 : ℂ) 1) e.open_source
    he.disc_subset
  filter_upwards [Ioc_mem_nhdsGT hτ] with ε hε
  have hS : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨χ₀, hχ₀, h₀1, h₀c, h₀s⟩ := Canon.exists_contDiff_bump hS e.open_source (hτe ε hε.2)
  let χ : ℂ × ℝ → ℝ := Real.smoothTransition ∘ χ₀
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hχ₀
  have hχs : tsupport χ ⊆ e.source :=
    (tsupport_comp_subset Real.smoothTransition.zero χ₀).trans h₀s
  have hχc : HasCompactSupport χ := h₀c.comp_left Real.smoothTransition.zero
  have hχ1 : ∀ᶠ q in 𝓝ˢ (closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε), χ q = 1 :=
    h₀1.mono fun q hq => by simp [χ, hq]
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    e.symm.transHomeomorph L.toHomeomorph
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    ψ.mem_maximalAtlas_of_contMDiffOn (L.contDiff.contMDiff.comp_contMDiffOn he.contMDiffOn_symm)
      (he.contMDiffOn.comp L.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy)
  let u : ℂ × ℝ → ℝ := fun q => capHeight ε q.2 - ‖q.1‖ ^ 2
  have hu : ContDiff ℝ ∞ (u ∘ L.symm) := (contDiff_capHeight_sub hε.1).comp L.symm.contDiff
  have hb : ContDiff ℝ ∞ (χ ∘ L.symm) := hχ.comp L.symm.contDiff
  have hb1 (y) : 0 ≤ (χ ∘ L.symm) y ∧ (χ ∘ L.symm) y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hK : IsCompact (L.symm ⁻¹' tsupport χ) := L.symm.toHomeomorph.isCompact_preimage.2 hχc
  have hKψ : L.symm ⁻¹' tsupport χ ⊆ ψ.target := fun y hy => hχs hy
  have hbK : ∀ y ∉ L.symm ⁻¹' tsupport χ, (χ ∘ L.symm) y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (f := χ) hy
  have hs (y) (hy : y ∈ ψ.target) (hyS : L.symm y ∉ closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) :
      SignType.sign (κ (ψ.symm y)) = SignType.sign ((u ∘ L.symm) y) :=
    sign_eq_sign_capHeight_sub he hε.1 hy hyS
  refine ⟨chartMix ψ (χ ∘ L.symm) (u ∘ L.symm) κ, contMDiff_chartMix hψ hK hKψ hb hbK hu hκ,
    fun p hp => mfderiv_chartMix_ne_zero hψ hK hKψ hb hbK hb1 hu hκ (fun y _ hy => ?_) hreg
      (fun y hy => ?_) hp, fun p hp => ?_, ?_⟩
  · intro h
    refine fderiv_capHeight_sub_ne_zero hε.1 hy (ContinuousLinearMap.ext fun v => ?_)
    have h1 := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (L v))
      (L.symm.comp_right_fderiv.symm.trans h)
    simpa using h1
  · by_cases hyS : L.symm y ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε
    · exact .inl (L.symm.continuous.continuousAt.eventually (hχ1.filter_mono (nhds_le_nhdsSet hyS)))
    · refine .inr ?_
      filter_upwards [ψ.open_target.mem_nhds (hKψ hy),
        (hS.isClosed.isOpen_compl.preimage L.symm.continuous).mem_nhds hyS] with z hz hzS
      exact hs z hz hzS
  · by_cases hpe : p ∈ e.target
    · have hq : e.symm p ∉ closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε := fun h =>
        hp ⟨_, h, e.right_inv hpe⟩
      have hy : L (e.symm p) ∈ ψ.target := by simpa [ψ] using e.map_target hpe
      have hyp : ψ.symm (L (e.symm p)) = p := by simp [ψ, hpe]
      have h1 := hs _ hy (by simpa using hq)
      have h2 := sign_chartMix hy (hb1 _).1 (hb1 _).2 (.inr h1)
      rw [hyp] at h1 h2
      exact h2.trans h1.symm
    · exact congrArg _ (if_neg hpe)
  · filter_upwards [hχ1, e.open_source.mem_nhdsSet.2 (hτe ε hε.2)] with q hq hqe
    refine ⟨hqe, ?_⟩
    have h := chartMix_symm (b := χ ∘ L.symm) (u := u ∘ L.symm) (h := κ) (ψ := ψ) (y := L q)
      (by simpa [ψ] using hqe)
    simpa [ψ, hq, u] using h

end FurtherProofs.KuperbergFramed

end
