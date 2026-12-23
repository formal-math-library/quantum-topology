/-
Isotopies that fix a point and carry a side through it to itself.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.ChartFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.Loop
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.Sides

/-!
# Keeping a side along an isotopy

An isotopy of a closed manifold of dimension at least three which fixes a point and whose end keeps
the side of a hypersurface through that point, near the point, may be changed near the point, its
end kept, so that all its stages keep the side there.

## Main results

* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_keeping_side`.
-/

noncomputable section

open Set Filter Function Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradients at the origin of a smooth family of functions form a smooth curve. -/
theorem exists_gradients {κ : ℝ → E → ℝ} {W : Set E} (hW : IsOpen W) (h0 : 0 ∈ W)
    (hκ : ContDiffOn ℝ ∞ (uncurry κ) (univ ×ˢ W)) :
    ∃ ν : ℝ → E, ContDiff ℝ ∞ ν ∧ ∀ t, fderiv ℝ (κ t) 0 = innerSL ℝ (ν t) := by
  let b := stdOrthonormalBasis ℝ E
  have hd : ContDiff ℝ ∞ fun t => fderiv ℝ (κ t) 0 := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.fderiv (n := ∞) (hκ.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, h0⟩))
      contDiffAt_const (by simp)
  refine ⟨fun t => ∑ i, fderiv ℝ (κ t) 0 (b i) • b i, ContDiff.sum fun i _ =>
    (hd.clm_apply contDiff_const).smul contDiff_const, fun t => ContinuousLinearMap.ext fun y => ?_⟩
  conv_lhs => rw [← b.sum_repr' y]
  simp [mul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {φ : OpenPartialHomeomorph M E} {w : M}

/-- A mixture with positive weight of two numbers of the same sign has this sign. -/
theorem sign_mix {a b c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : θ ≠ 0 → SignType.sign b = SignType.sign a) :
    SignType.sign ((1 - θ) * (c * a) + θ * b) = SignType.sign a := by
  rcases hθ.1.eq_or_lt with rfl | h0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [sign_neg ha, sign_neg]
      have := mul_neg_of_pos_of_neg hc ha
      linarith
    · simp
    · rw [sign_pos ha, sign_pos]
      have := mul_pos hc ha
      linarith
  have h1 := h h0.ne'
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [sign_neg ha] at h1 ⊢
    rw [sign_eq_neg_one_iff] at h1 ⊢
    have h2 := mul_neg_of_pos_of_neg h0 h1
    have h3 := mul_nonpos_of_nonneg_of_nonpos hθ1 (mul_neg_of_pos_of_neg hc ha).le
    linarith
  · rw [sign_zero, sign_eq_zero_iff] at h1
    simp [h1]
  · rw [sign_pos ha] at h1 ⊢
    rw [sign_eq_one_iff] at h1 ⊢
    have h2 := mul_pos h0 h1
    have h3 := mul_nonneg hθ1 (mul_pos hc ha).le
    linarith

variable [T2Space M]

/-- **Keeping a side.** An isotopy whose end keeps the side `⟪e, φ⟫ < 0` near a fixed point may be
changed, its end kept, so that it keeps the sides there at all times. -/
theorem IsIsotopyOn.exists_keeping_side (hE : 2 < finrank ℝ E)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hw : w ∈ φ.source) (hφw : φ w = 0) {e : E}
    (he : ‖e‖ = 1) {P : Set M} (hwP : w ∈ P) (hP : ∀ᶠ x in 𝓝 w, x ∈ P → x = w)
    {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hΨ : IsIsotopyOn univ P Ψ)
    (hΨ1 : ∀ᶠ x in 𝓝 w, ⟪e, φ (Ψ 1 x)⟫ < 0 ↔ ⟪e, φ x⟫ < 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsIsotopyOn univ P Φ ∧ (∀ x, Φ 1 x = Ψ 1 x) ∧
      ∀ᶠ x in 𝓝 w, ∀ t ∈ Icc (0 : ℝ) 1,
        SignType.sign ⟪e, φ (Φ t x)⟫ = SignType.sign ⟪e, φ x⟫ := by
  have h0t : (0 : E) ∈ φ.target := hφw ▸ φ.map_source hw
  have hφ0 : φ.symm 0 = w := by rw [← hφw, φ.left_inv hw]
  have hw' : ∀ t, (Ψ t).symm w = w := fun t => (Ψ t).symm_apply_eq.2 (hΨ.eq_of_mem t w hwP).symm
  have hinv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => (Ψ p.1).symm p.2 :=
    fun p => contMDiffAt_symm_family hΨ.contMDiff BoundarylessManifold.isInteriorPoint
  -- the time
  let a : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have haI : ∀ t, a t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ha0 : ∀ t ≤ 0, a t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have ha1 : ∀ t, 1 / 2 ≤ t → a t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the functions whose sides are carried along
  obtain ⟨W, hWφ, hW, h0W⟩ := exists_chart_domain hw hφw hinv.continuous hw' (Q := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  let F : ℝ → E → E := fun t y => φ ((Ψ (a t)).symm (φ.symm y))
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ W) := contDiffOn_chart_family hφ hinv ha
    fun y hy => ⟨(hWφ y hy).1, fun t => (hWφ y hy).2.1 _ (haI t)⟩
  have hF0 : ∀ t, F t 0 = 0 := fun t => by simp [F, hφ0, hw', hφw]
  have hFd : ∀ t, Bijective (fderiv ℝ (F t) 0) := fun t =>
    bijective_fderiv_chart hφ hw hφw (Ψ (a t)).symm (hw' _)
  let κ : ℝ → E → ℝ := fun t y => ⟪e, F t y⟫
  have hκ : ContDiffOn ℝ ∞ (uncurry κ) (univ ×ˢ W) := contDiffOn_const.inner ℝ hF
  have hFt : ∀ t, ContDiffAt ℝ ∞ (F t) 0 := fun t =>
    ContDiffAt.comp (0 : E) (g := uncurry F) (f := fun y : E => (t, y))
      (hF.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, h0W⟩))
      (contDiffAt_const.prodMk contDiffAt_id)
  have hκd : ∀ t, fderiv ℝ (κ t) 0 = (innerSL ℝ e).comp (fderiv ℝ (F t) 0) := fun t =>
    ((innerSL ℝ e).hasFDerivAt.comp (0 : E)
      ((hFt t).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hld : fderiv ℝ (fun y => ⟪e, y⟫) (0 : E) = innerSL ℝ e := (innerSL ℝ e).fderiv
  have hld0 : fderiv ℝ (fun y => ⟪e, y⟫) (0 : E) ≠ 0 := fun h => he0 (by
    simpa [hld] using DFunLike.congr_fun h e)
  have hκd0 : ∀ t, fderiv ℝ (κ t) 0 ≠ 0 := fun t h => by
    obtain ⟨v, hv⟩ := (hFd t).2 e
    have := DFunLike.congr_fun (hκd t) v
    rw [h] at this
    simp [hv, he] at this
  have hsign : ∀ t, 1 / 2 ≤ t →
      ∀ᶠ y in 𝓝 (0 : E), SignType.sign (κ t y) = SignType.sign ⟪e, y⟫ := fun t ht => by
    refine eventually_sign_eq ((contDiffAt_const.inner ℝ (hFt t))) (hκd0 t)
      (innerSL ℝ e).contDiff.contDiffAt hld0 ?_
    have hc : Tendsto (fun y : E => (Ψ 1).symm (φ.symm y)) (𝓝 0) (𝓝 w) := by
      have h1 := (φ.symm.continuousAt h0t).tendsto
      rw [hφ0] at h1
      have h2 := ((Ψ 1).symm.continuous.tendsto w).comp h1
      rwa [hw'] at h2
    filter_upwards [hc.eventually hΨ1, hW.mem_nhds h0W] with y hy hyW
    rw [(Ψ 1).apply_symm_apply, φ.right_inv (hWφ y hyW).1] at hy
    simp only [κ, F, ha1 t ht]
    exact hy.symm
  obtain ⟨μ, hμ, hμκ⟩ := exists_gradients hW h0W hκ
  have hμ0 : ∀ t, μ t ≠ 0 := fun t h => hκd0 t (by rw [hμκ, h, map_zero])
  have hκle : ∀ t ≤ 0, ∀ y ∈ W, κ t y = ⟪e, y⟫ := fun t ht y hy => by
    have h1 : (Ψ (a t)).symm (φ.symm y) = φ.symm y := by
      rw [ha0 t ht]
      exact (Ψ 0).symm_apply_eq.2 (hΨ.apply_zero _).symm
    simp only [κ, F, h1, φ.right_inv (hWφ y hy).1]
  have hμle : ∀ t ≤ 0, μ t = e := fun t ht => by
    have h1 : κ t =ᶠ[𝓝 0] fun y => ⟪e, y⟫ := by
      filter_upwards [hW.mem_nhds h0W] with y hy using hκle t ht y hy
    have h2 := hμκ t
    rw [h1.fderiv_eq, hld] at h2
    exact ext_inner_right ℝ fun v => by simpa using (DFunLike.congr_fun h2 v).symm
  have hμge : ∀ t, 1 / 2 ≤ t → ∃ c : ℝ, 0 < c ∧ μ t = c • e := fun t ht => by
    obtain ⟨c, hc, h⟩ := exists_pos_smul_eq ((contDiffAt_const.inner ℝ (hFt t)).differentiableAt
      (by simp)) (hκd0 t) (innerSL ℝ e).differentiableAt hld0 (by simp [hF0]) (by simp)
        (hsign t ht)
    refine ⟨c, hc, ext_inner_right ℝ fun v => ?_⟩
    have h2 := DFunLike.congr_fun ((hμκ t).symm.trans h) v
    rw [(innerSL ℝ e).fderiv] at h2
    simpa [inner_smul_left] using h2
  -- the loop that turns the sides back
  have hμn : ∀ t, 0 < ‖μ t‖ := fun t => norm_pos_iff.2 (hμ0 t)
  have hμi : ContDiff ℝ ∞ fun t => ‖μ t‖⁻¹ := (hμ.norm ℝ hμ0).inv fun t => (hμn t).ne'
  let ν : ℝ → E := fun t => ‖μ t‖⁻¹ • μ t
  have hν : ContDiff ℝ ∞ ν := hμi.smul hμ
  obtain ⟨q, hq, hνq⟩ := exists_unit_forall_ne hE hν
  obtain ⟨O, hOφ, hO, h0O⟩ : ∃ O : Set E, (∀ y ∈ O, y ∈ φ.target ∧
      (φ.symm y ∈ P → φ.symm y = w)) ∧ IsOpen O ∧ 0 ∈ O := by
    have h1 := (φ.symm.continuousAt h0t).tendsto
    rw [hφ0] at h1
    exact eventually_nhds_iff.1 (Eventually.and (φ.open_target.mem_nhds h0t) (h1.eventually hP))
  obtain ⟨G, hG, hG1, hG0, hGκ⟩ := exists_loop_turning (e := e) (q := q) (he.trans hq.symm) hν
    (fun t => by simp [ν, norm_smul, (hμn t).ne', hq]) hνq hee
    (fun t ht => by simp [ν, hμle t ht, he])
    (fun t ht => by
      obtain ⟨c, hc, h⟩ := hμge t ht
      simp [ν, h, norm_smul, he, abs_of_pos hc, smul_smul, hc.ne'])
    (κ := fun t y => ‖μ t‖⁻¹ * κ t y) hW h0W
    ((hμi.comp contDiff_fst).contDiffOn.mul hκ) (fun t => by simp [κ, hF0])
    (fun t => ((((contDiffAt_const.inner ℝ (hFt t)).differentiableAt
      (by simp)).hasFDerivAt.const_mul ‖μ t‖⁻¹).congr_fderiv (ContinuousLinearMap.ext fun v => by
        have := DFunLike.congr_fun (hμκ t) v
        simp only [κ] at this
        simp [ν, this])))
    (fun t ht y hy => by simp [hκle t ht y hy, hμle t ht, he]) hO h0O
  obtain ⟨Γ, L, hLO, -, hΓ, hΓG⟩ := exists_isIsotopyOn_implant hφ hG hO fun y hy => (hOφ y hy).1
  refine ⟨fun t => (Ψ (a t)).trans (Γ t), ⟨?_, fun x => ?_, fun _ _ h => (h trivial).elim,
    fun t x hx => ?_⟩, fun x => ?_, ?_⟩
  · exact hΓ.contMDiff.comp (contMDiff_fst.prodMk (hΨ.contMDiff.comp
      ((ha.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  · show Γ 0 (Ψ (a 0) x) = x
    rw [hΓ.apply_zero, ha0 0 le_rfl, hΨ.apply_zero]
  · show Γ t (Ψ (a t) x) = x
    rw [hΨ.eq_of_mem _ x hx]
    by_cases hxO : x ∈ φ.symm '' O
    · obtain ⟨z, hz, rfl⟩ := hxO
      have h1 : z = 0 := by rw [← φ.right_inv (hOφ z hz).1, (hOφ z hz).2 hx, hφw]
      rw [hΓG t z hz, h1, hG0]
    · exact hΓ.eq_of_notMem t x fun h => hxO (hLO h)
  · show Γ 1 (Ψ (a 1) x) = Ψ 1 x
    rw [ha1 1 (by norm_num)]
    by_cases hxO : Ψ 1 x ∈ φ.symm '' O
    · obtain ⟨z, hz, h⟩ := hxO
      rw [← h, hΓG 1 z hz, hG1 1 le_rfl]
    · exact hΓ.eq_of_notMem 1 _ fun h => hxO (hLO h)
  · have h1 : ∀ᶠ x in 𝓝 w, ∀ t ∈ Icc (0 : ℝ) 1, Ψ (a t) x ∈ φ.source ∧
        φ (Ψ (a t) x) ∈ O ∧ φ (Ψ (a t) x) ∈ W ∧
        SignType.sign (κ 1 (φ (Ψ (a t) x))) = SignType.sign ⟪e, φ (Ψ (a t) x)⟫ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ⟪e, G s (φ (Ψ (a t) x))⟫ =
          (1 - Real.smoothTransition (2 * s - 1)) * (‖μ s‖⁻¹ * κ s (φ (Ψ (a t) x))) +
            Real.smoothTransition (2 * s - 1) * ⟪e, φ (Ψ (a t) x)⟫ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Tendsto (fun p : M × ℝ => Ψ (a p.2) p.1) (𝓝 (w, t)) (𝓝 w) := by
        have h2 : Continuous fun p : M × ℝ => Ψ (a p.2) p.1 :=
          hΨ.contMDiff.continuous.comp ((ha.continuous.comp continuous_snd).prodMk continuous_fst)
        exact h2.tendsto' _ _ (hΨ.eq_of_mem _ w hwP)
      have hφc : Tendsto φ (𝓝 w) (𝓝 0) := by
        have := (φ.continuousAt hw).tendsto
        rwa [hφw] at this
      exact (hc.eventually (φ.open_source.eventually_mem hw)).and ((hφc.comp hc).eventually
        ((hO.eventually_mem h0O).and ((hW.eventually_mem h0W).and
          ((hsign 1 (by norm_num)).and hGκ))))
    filter_upwards [h1] with x hx t ht
    obtain ⟨h2, h3, h4, h5, h6⟩ := hx t ht
    have h7 : φ (Γ t (Ψ (a t) x)) = G t (φ (Ψ (a t) x)) := by
      conv_lhs => rw [← φ.left_inv h2]
      rw [hΓG t _ h3, φ.right_inv (hOφ _ (hG.mapsTo t h3)).1]
    have h8 : ∀ s, a s = a t → κ s (φ (Ψ (a t) x)) = ⟪e, φ x⟫ := fun s hs => by
      simp only [κ, F, φ.left_inv h2, hs, (Ψ (a t)).symm_apply_apply]
    show SignType.sign ⟪e, φ (Γ t (Ψ (a t) x))⟫ = _
    rw [h7, h6 t ht, h8 t rfl]
    refine sign_mix (inv_pos.2 (hμn t)) ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩ fun hθ => ?_
    have ht2 : 1 / 2 ≤ t := by
      by_contra! hlt
      exact hθ (Real.smoothTransition.zero_of_nonpos (by linarith))
    rw [← h5, h8 1 ((ha1 1 (by norm_num)).trans (ha1 t ht2).symm)]

end FurtherTheory.FloerNaturality

end
