/-
Smooth functions of maps that decay exponentially at an end of a strip.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndDecay

/-!
# Functions of maps that decay

A map that decays exponentially at an end of the strip, with all derivatives, is inserted in a
smooth function.  The values tend exponentially, with all derivatives, to the value at zero.

## Main results

* `KnotContact.IsExpDecaying.prodMk_fderivWithin`: the derivative decays as well.
* `KnotContact.IsExpDecaying.comp_sub`: smooth functions of maps that decay.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (HasUniformDerivBounds)

namespace KnotContact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ R : ℝ} {f : ℂ → E}

/-- The points of a half plane beyond a line are a neighbourhood of each. -/
theorem isOpen_endSide (σ R : ℝ) : IsOpen {w : ℂ | R < σ * w.re} :=
  isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)

/-- A map of an end of the strip is smooth up to the edges. -/
theorem contDiffWithinAt_of_end (hf : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re}) {w : ℂ}
    (hw : w ∈ endStrip) (hR : R < σ * w.re) : ContDiffWithinAt ℝ ∞ f endStrip w :=
  (hf w ⟨hw, hR.le⟩).mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_endSide σ R).mem_nhds hR)] with v hv hv'
    exact ⟨hv, le_of_lt hv'⟩)

/-- The decay depends only on the values far out. -/
theorem IsExpDecaying.congr (h : IsExpDecaying σ f) {g : ℂ → E}
    (he : ∀ w ∈ endStrip, R < σ * w.re → g w = f w) : IsExpDecaying σ g := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := h n
  refine ⟨δ, hδ, C, max N (R + 1), fun w hw hR => ?_⟩
  have hR' : R < σ * w.re := by linarith [(le_max_right _ _).trans hR]
  have h1 : g =ᶠ[𝓝[endStrip] w] f := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_endSide σ R).mem_nhds hR')] with v hv hv' using he v hv hv'
  rw [h1.iteratedFDerivWithin_eq (he w hw hR')]
  exact hC w hw ((le_max_left _ _).trans hR)

/-- Far out a map that decays has bounded derivatives of every order. -/
theorem IsExpDecaying.exists_hasUniformDerivBounds (h : IsExpDecaying σ f)
    (hf : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re}) (n : ℕ) :
    ∃ N, R ≤ N ∧ ∀ N' ≥ N,
      HasUniformDerivBounds n (fun _ : Unit => f) (endStrip ∩ {w | N' < σ * w.re}) := by
  choose δ hδ C R' hC using h
  have h0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), |R' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|R| + ∑ i ∈ Finset.range (n + 1), |R' i|, (le_abs_self R).trans
    (le_add_of_nonneg_right h0), fun N hN => ⟨fun _ w hw => ?_, fun i hi => ⟨|C i|,
      fun _ w hw => ?_⟩⟩⟩
  · exact ((contDiffWithinAt_of_end hf hw.1 (((le_abs_self R).trans (by linarith)).trans_lt
      hw.2)).mono inter_subset_left).of_le (by exact_mod_cast le_top)
  · have h1 : |R' i| ≤ ∑ i ∈ Finset.range (n + 1), |R' i| :=
      Finset.single_le_sum (f := fun i => |R' i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 (by exact_mod_cast hi))
    have h2 : N < σ * w.re := hw.2
    rw [iteratedFDerivWithin_inter_open (isOpen_endSide σ N) hw.2]
    refine (hC i w hw.1 (by linarith [le_abs_self (R' i), abs_nonneg R])).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    nlinarith [hδ i, abs_nonneg R]

/-- A map that decays exponentially does so together with its derivative. -/
theorem IsExpDecaying.prodMk_fderivWithin (h : IsExpDecaying σ f)
    (hf : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re}) :
    IsExpDecaying σ fun w => (f w, fderivWithin ℝ f endStrip w) := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := h n
  obtain ⟨δ', hδ', C', N', hC'⟩ := h (n + 1)
  refine ⟨min δ δ', lt_min hδ hδ', max |C| |C'|, max (max N N') (max 0 (R + 1)), fun w hw hR => ?_⟩
  simp only [max_le_iff] at hR
  have hfw := contDiffWithinAt_of_end hf hw (by linarith)
  have hs := uniqueDiffOn_endStrip
  rw [iteratedFDerivWithin_prodMk (n := n) (hfw.of_le (by exact_mod_cast le_top))
    ((hfw.fderivWithin_right hs (m := n) (by exact_mod_cast le_top) hw)) hs hw le_rfl,
    ContinuousMultilinearMap.opNorm_prod, norm_iteratedFDerivWithin_fderivWithin hs hw]
  refine max_le ((hC w hw hR.1.1).trans ?_) ((hC' w hw hR.1.2).trans ?_)
  · exact mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) (Real.exp_le_exp.2 (by
      nlinarith [min_le_left δ δ'])) (Real.exp_pos _).le ((abs_nonneg _).trans (le_max_left _ _))
  · exact mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) (Real.exp_le_exp.2 (by
      nlinarith [min_le_right δ δ'])) (Real.exp_pos _).le ((abs_nonneg _).trans (le_max_left _ _))

/-- A map that decays is small far out. -/
theorem IsExpDecaying.exists_norm_lt (h : IsExpDecaying σ f) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ w ∈ endStrip, N ≤ σ * w.re → ‖f w‖ < r := by
  obtain ⟨δ, hδ, C, N, hC⟩ := h 0
  have h1 : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  rw [mul_zero] at h1
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (h1.eventually (eventually_lt_nhds hr))
  exact ⟨max N N', fun w hw hR => norm_iteratedFDerivWithin_zero.symm.trans_lt
    ((hC w hw ((le_max_left _ _).trans hR)).trans_lt (hN' _ ((le_max_right _ _).trans hR)))⟩

/-- **Smooth functions** of the height in the strip and of a map that decays exponentially tend
exponentially to their values at zero. -/
theorem IsExpDecaying.comp_sub [FiniteDimensional ℝ E] (hσ : σ = 1 ∨ σ = -1)
    (h : IsExpDecaying σ f) (hf : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re})
    {G : ℝ × E → F} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (h0 : ∀ θ ∈ Icc 0 Real.pi, (θ, (0 : E)) ∈ Ω) :
    IsExpDecaying σ fun w => G (w.im, f w) - G (w.im, 0) := by
  set K : Set (ℝ × E) := Icc 0 Real.pi ×ˢ {0}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ (by
    rintro ⟨θ, _⟩ ⟨hθ, rfl⟩
    exact h0 θ hθ)
  have : ProperSpace (ℝ × E) := FiniteDimensional.proper ℝ _
  have hK' : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hsub := Metric.thickening_subset_cthickening r K
  obtain ⟨N₀, hN₀⟩ := h.exists_norm_lt hr
  have hmem : ∀ w ∈ endStrip, (w.im, (0 : E)) ∈ K := fun w hw => ⟨hw, rfl⟩
  have hmaps : ∀ w ∈ endStrip, N₀ ≤ σ * w.re → (w.im, f w) ∈ Metric.thickening r K :=
    fun w hw hR => Metric.mem_thickening_iff.2 ⟨_, hmem w hw, by
      simpa [Prod.dist_eq] using hN₀ w hw hR⟩
  have hmaps0 : ∀ w ∈ endStrip, (w.im, (0 : E)) ∈ Metric.thickening r K :=
    fun w hw => Metric.self_subset_thickening hr K (hmem w hw)
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  obtain ⟨L, hL⟩ := hK'.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hrΩ)
  obtain ⟨δ, hδ, C, N₁, hC⟩ := h 0
  refine ScaledHalfPlane.isExpDecaying_of_bounded (R := max R (max N₀ N₁)) hσ ?_ (fun n => ?_) hδ
    (M := |L| * C) fun w hw hR => ?_
  · refine (hG.comp (him.contDiffOn.prodMk (hf.mono fun w hw =>
      ⟨hw.1, (le_max_left _ _).trans hw.2⟩)) fun w hw => hrΩ (hsub (hmaps w hw.1 ?_))).sub
      (hG.comp (him.prodMk contDiff_const).contDiffOn fun w hw => hrΩ (hsub (hmaps0 w hw.1)))
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hw.2)
  · obtain ⟨N, -, hb⟩ := h.exists_hasUniformDerivBounds hf n
    have ho := isOpen_endSide σ (max N N₀)
    have hs := uniqueDiffOn_endStrip.inter ho
    have ht := (Metric.isOpen_thickening (δ := r) (E := K)).uniqueDiffOn (𝕜 := ℝ)
    have hG' : HasUniformDerivBounds n (fun _ : Unit => G) (Metric.thickening r K) :=
      .of_contDiffOn_isCompact (hG.of_le (by exact_mod_cast le_top)) hΩ.uniqueDiffOn hK' hrΩ hsub ht
    have him' : HasUniformDerivBounds n (fun _ : Unit => fun w : ℂ => w.im)
        (endStrip ∩ {w | max N N₀ < σ * w.re}) :=
      (HasUniformDerivBounds.of_fderivWithin hs (C := Real.pi) (n := ⊤) (fun _ w hw =>
        abs_le.2 ⟨by linarith [hw.1.1, Real.pi_pos], hw.1.2⟩)
        (fun _ => Complex.imCLM.differentiable.differentiableOn)
        ((HasUniformDerivBounds.of_const (c := fun _ => Complex.imCLM) fun _ => le_rfl).congr
          fun _ w hw => Complex.imCLM.fderivWithin (hs w hw))).of_le le_top
    obtain ⟨A, hA⟩ := ((hG'.comp (him'.prodMk (hb _ (le_max_left _ _)) hs) ht hs fun _ w hw =>
      hmaps w hw.1 ((le_max_right _ _).trans (le_of_lt hw.2))).sub (hG'.comp (him'.prodMk
        (HasUniformDerivBounds.of_const (c := fun _ => (0 : E)) fun _ => le_rfl) hs) ht hs
          fun _ w hw => hmaps0 w hw.1) hs).2 n le_rfl
    refine ⟨A, max N N₀ + 1, fun w hw hR => ?_⟩
    have hR' : max N N₀ < σ * w.re := by linarith
    rw [← iteratedFDerivWithin_inter_open ho hR']
    exact hA () w ⟨hw, hR'⟩
  · simp only [max_le_iff] at hR
    have hb := Metric.ball_subset_thickening (hmem w hw) r
    refine ((convex_ball (w.im, (0 : E)) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := |L|)
      (fun x hx => (hG.contDiffAt (hΩ.mem_nhds (hrΩ (hsub (hb hx))))).differentiableAt (by simp))
      (fun x hx => (hL x (hsub (hb hx))).trans (le_abs_self L)) (Metric.mem_ball_self hr)
      (Metric.mem_ball.2 (by simpa [Prod.dist_eq] using hN₀ w hw hR.2.1))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)
    refine le_trans (le_of_eq ?_) (hC w hw hR.2.2)
    simp

end KnotContact
