/-
Smooth functions of functions that decay at an end of the strip.
-/
import Canon.Lemmas.KnotContact.HalfPlane.StripBound

/-!
# Decay at an end of the strip

A smooth function `Φ (θ, y)` with `Φ (θ, 0) = 0` decays exponentially, with all derivatives, at an
end of the strip, if `θ` is `im w` and `y` is a function that decays there.

## Main results

* `KnotContact.isExpDecaying_prodMk`: pairs of decaying functions.
* `KnotContact.IsExpDecaying.fderivWithin`: the derivative decays.
* `KnotContact.IsExpDecaying.exists_norm_le`: decaying functions are bounded near the end.
* `KnotContact.isExpDecaying_of_comp`: the statement above.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : ℝ}

/-- A pair of decaying functions decays. -/
theorem isExpDecaying_prodMk {f : ℂ → E} {g : ℂ → F} (hf : IsExpDecaying σ f)
    (hg : IsExpDecaying σ g) (hf' : ContDiffOn ℝ ∞ f endStrip) (hg' : ContDiffOn ℝ ∞ g endStrip) :
    IsExpDecaying σ fun w => (f w, g w) := fun n => by
  obtain ⟨δ, hδ, C, R, h⟩ := hf n
  obtain ⟨δ', hδ', C', R', h'⟩ := hg n
  refine ⟨min δ δ', lt_min hδ hδ', max (max C C') 0, max (max R R') 0, fun w hw hr => ?_⟩
  simp only [max_le_iff] at hr
  rw [iteratedFDerivWithin_prodMk ((hf' w hw).of_le (by exact_mod_cast le_top))
    ((hg' w hw).of_le (by exact_mod_cast le_top)) uniqueDiffOn_endStrip hw le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  have key {γ B : ℝ} (hγ : min δ δ' ≤ γ) (hB : B ≤ max (max C C') 0) :
      B * Real.exp (-γ * (σ * w.re)) ≤
        max (max C C') 0 * Real.exp (-min δ δ' * (σ * w.re)) :=
    mul_le_mul hB (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hγ) hr.2))
      (Real.exp_pos _).le (le_max_right _ _)
  exact max_le ((h w hw hr.1.1).trans (key (min_le_left _ _) (by simp)))
    ((h' w hw hr.1.2).trans (key (min_le_right _ _) (by simp)))

/-- The derivative of a decaying function decays. -/
theorem IsExpDecaying.fderivWithin {f : ℂ → E} (hf : IsExpDecaying σ f) :
    IsExpDecaying σ (fderivWithin ℝ f endStrip) := fun n => by
  obtain ⟨δ, hδ, C, R, h⟩ := hf (n + 1)
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_endStrip hw]
  exact h w hw hr

/-- Near the end a decaying function is bounded. -/
theorem IsExpDecaying.exists_norm_le {f : ℂ → E} (hf : IsExpDecaying σ f) :
    ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → ‖f w‖ ≤ C := by
  obtain ⟨δ, hδ, C, R, h⟩ := hf 0
  refine ⟨|C|, max R 0, fun w hw hr => ?_⟩
  rw [max_le_iff] at hr
  have h1 := h w hw hr.1
  rw [norm_iteratedFDerivWithin_zero] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_)))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) hr.2

/-- Near a compact set of parameters a smooth function that vanishes with its second argument is at
most a multiple of it. -/
theorem exists_norm_le_mul {V : Set E} (hV : IsOpen V) (h0V : (0 : E) ∈ V) {Φ : ℝ × E → F}
    (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ V)) (h0 : ∀ θ : ℝ, Φ (θ, 0) = 0) {K : Set ℝ}
    (hK : IsCompact K) : ∃ C ε : ℝ, 0 < ε ∧ ∀ θ ∈ K, ∀ y : E, ‖y‖ < ε → ‖Φ (θ, y)‖ ≤ C * ‖y‖ := by
  refine hK.induction_on (p := fun K => ∃ C ε : ℝ, 0 < ε ∧ ∀ θ ∈ K, ∀ y : E, ‖y‖ < ε →
    ‖Φ (θ, y)‖ ≤ C * ‖y‖) ⟨0, 1, one_pos, by simp⟩ ?_ ?_ fun θ _ => ?_
  · rintro s t hst ⟨C, ε, hε, h⟩
    exact ⟨C, ε, hε, fun θ hθ => h θ (hst hθ)⟩
  · rintro s t ⟨C, ε, hε, h⟩ ⟨C', ε', hε', h'⟩
    refine ⟨max C C', min ε ε', lt_min hε hε', fun θ hθ y hy => ?_⟩
    rw [lt_min_iff] at hy
    rcases hθ with hθ | hθ
    · exact (h θ hθ y hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' θ hθ y hy.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · obtain ⟨C, t, ht, hC⟩ := ((hΦ.contDiffAt (x := (θ, 0)) ((isOpen_univ.prod hV).mem_nhds
      ⟨mem_univ θ, h0V⟩)).of_le (by exact_mod_cast le_top)).exists_lipschitzOnWith
    rw [nhds_prod_eq, mem_prod_iff] at ht
    obtain ⟨t₁, h₁, t₂, h₂, ht⟩ := ht
    obtain ⟨ε, hε, h₂⟩ := Metric.mem_nhds_iff.1 h₂
    refine ⟨t₁, mem_nhdsWithin_of_mem_nhds h₁, C, ε, hε, fun x hx y hy => ?_⟩
    have := hC.dist_le_mul (x, y) (ht ⟨hx, h₂ (by simpa using hy)⟩) (x, 0)
      (ht ⟨hx, h₂ (Metric.mem_ball_self hε)⟩)
    simpa [dist_eq_norm, h0, Prod.norm_def] using this

/-- Near an end of the strip, a smooth function of `im w` and of a decaying function decays if it
vanishes with the latter. -/
theorem isExpDecaying_of_comp {g : ℂ → E} (hd : IsExpDecaying σ g) (hg : ContDiffOn ℝ ∞ g endStrip)
    {V : Set E} (hV : IsOpen V) (h0V : (0 : E) ∈ V) {Φ : ℝ × E → F}
    (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ V)) (h0 : ∀ θ : ℝ, Φ (θ, 0) = 0) {f : ℂ → F} {R : ℝ}
    (hf : ∀ w ∈ endStrip, R ≤ σ * w.re → g w ∈ V ∧ f w = Φ (w.im, g w)) : IsExpDecaying σ f := by
  intro n
  induction n generalizing E F R with
  | zero =>
    obtain ⟨C, ε, hε, hC⟩ := exists_norm_le_mul hV h0V hΦ h0 (isCompact_Icc (a := 0) (b := Real.pi))
    obtain ⟨δ, hδ, C', R', h⟩ := hd 0
    simp only [norm_iteratedFDerivWithin_zero] at h ⊢
    have ht : Tendsto (fun r : ℝ => C' * Real.exp (-δ * r)) atTop (𝓝 (C' * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C'
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
    refine ⟨δ, hδ, |C| * C', max (max R R') N, fun w hw hr => ?_⟩
    simp only [max_le_iff] at hr
    have h1 := h w hw hr.1.2
    rw [(hf w hw hr.1.1).2, mul_assoc]
    refine (hC _ hw _ (h1.trans_lt (hN _ hr.2))).trans ?_
    exact mul_le_mul (le_abs_self C) h1 (norm_nonneg _) (abs_nonneg C)
  | succ n ih =>
    have hd' {p : ℝ × E} (hp : p.2 ∈ V) : HasFDerivAt Φ (fderiv ℝ Φ p) p :=
      ((hΦ.contDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have hg' := hg.fderivWithin uniqueDiffOn_endStrip (m := ∞) (by simp)
    set Φ' : ℝ × E × (ℂ →L[ℝ] E) → ℂ →L[ℝ] F := fun p => (fderiv ℝ Φ (p.1, p.2.1)).comp
      ((ContinuousLinearMap.inl ℝ ℝ E).comp Complex.imCLM +
        (ContinuousLinearMap.inr ℝ ℝ E).comp p.2.2) with hΦ'
    have h1 : ContDiffOn ℝ ∞ Φ' (univ ×ˢ V ×ˢ univ) :=
      ((hΦ.fderiv_of_isOpen (isOpen_univ.prod hV) (by simp)).comp
        (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun p hp => ⟨mem_univ _, hp.2.1⟩).clm_comp
        (by fun_prop)
    have h2 (θ : ℝ) : Φ' (θ, 0) = 0 := by
      have h3 := ((hd' (p := (θ, 0)) h0V).comp θ
        ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ))).unique
        ((hasFDerivAt_const (0 : F) θ).congr_of_eventuallyEq (.of_forall fun θ => h0 θ))
      ext v
      simpa [hΦ'] using congrArg (fun L => L v.im) h3
    have h3 : ∀ w ∈ endStrip, R + 1 ≤ σ * w.re → (g w, fderivWithin ℝ g endStrip w) ∈ V ×ˢ univ ∧
        fderivWithin ℝ f endStrip w = Φ' (w.im, g w, fderivWithin ℝ g endStrip w) := by
      intro w hw hr
      refine ⟨⟨(hf w hw (by linarith)).1, mem_univ _⟩, ?_⟩
      have h4 : f =ᶠ[𝓝[endStrip] w] fun w => Φ (w.im, g w) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
          (continuous_const (y := R)) (continuous_const.mul Complex.continuous_re)).mem_nhds
          (show R < σ * w.re by linarith))] with v hv hv' using (hf v hv hv'.le).2
      have h5 := (hd' (p := (w.im, g w)) (hf w hw (by linarith)).1).comp_hasFDerivWithinAt w
        (Complex.imCLM.hasFDerivWithinAt.prodMk
          ((hg w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt)
      rw [(h5.congr_of_eventuallyEq h4 (hf w hw (by linarith)).2).fderivWithin
        (uniqueDiffOn_endStrip w hw)]
      ext v
      simp [hΦ', ← map_add]
    obtain ⟨δ, hδ, C, N, h⟩ := ih (isExpDecaying_prodMk hd hd.fderivWithin hg hg')
      (hg.prodMk hg') (hV.prod isOpen_univ) ⟨h0V, mem_univ _⟩ h1 h2 h3
    refine ⟨δ, hδ, C, N, fun w hw hr => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_endStrip hw]
    exact h w hw hr

end KnotContact

end
