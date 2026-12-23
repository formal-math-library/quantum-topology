/-
The position and the height of the strip between two chords that are born together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Dirichlet
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Lens
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Position and height of the strip at a fold

The strip at a fold goes over the lens between the two sheets.  The logarithm of the length of its
covectors and its position on the lines are the real and the imaginary part of a function `G` on the
strip `0 ≤ im w ≤ π` with given `G_x + i G_y` and given imaginary part on the edges.

## Main results

* `KnotContact.LineFamily.IsFold.exists_potential`: there is such a function.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A function with a smooth derivative is smooth. -/
theorem contDiffOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf' : ContDiffOn ℝ ∞ f' s) (h : ∀ x ∈ s, HasDerivAt f (f' x) x) : ContDiffOn ℝ ∞ f s :=
  (contDiffOn_infty_iff_deriv_of_isOpen hs).2
    ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt,
      hf'.congr fun x hx => (h x hx).deriv⟩

/-- A smooth function on an interval has a smooth primitive. -/
theorem exists_primitive {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo (-r) r) ∧ g 0 = 0 ∧
      ∀ x ∈ Ioo (-r) r, HasDerivAt g (f x) x := by
  have h (x : ℝ) (hx : x ∈ Ioo (-r) r) : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.continuousOn.mono (ordConnected_Ioo.uIcc_subset (by simp [hr]) hx)).intervalIntegrable)
      (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx))
  exact ⟨_, contDiffOn_of_hasDerivAt isOpen_Ioo hf h, intervalIntegral.integral_same, h⟩

theorem sq_sub_sq_pos {ϱ x : ℝ} (hx : x ∈ Ioo (-ϱ) ϱ) : 0 < ϱ ^ 2 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

theorem hasDerivAt_arcHeight {ϱ x : ℝ} (a : ℝ) (hx : x ∈ Ioo (-ϱ) ϱ) :
    HasDerivAt (arcHeight ϱ a) (-x / √(ϱ ^ 2 - x ^ 2)) x := by
  refine ((((hasDerivAt_pow 2 x).const_sub (ϱ ^ 2)).sqrt (sq_sub_sq_pos hx).ne').sub_const
    _).congr_deriv ?_
  push_cast
  ring

theorem contDiffOn_arcHeight (ϱ a : ℝ) : ContDiffOn ℝ ∞ (arcHeight ϱ a) (Ioo (-ϱ) ϱ) :=
  ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun _ hx => (sq_sub_sq_pos hx).ne').sub
    contDiffOn_const

namespace LineFamily

variable {F : LineFamily} {L : Set Phase} {r b ϱ a ε : ℝ} {h : ℝ → ℝ}

/-- A primitive `H` of the density, a primitive `H₁` of `H`, and the part `M` of the position of the
upper sheet that does not come from them. -/
theorem IsFold.exists_primitives (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) :
    ∃ H H₁ M : ℝ → ℝ, ContDiffOn ℝ ∞ H (Ioo (-r) r) ∧ ContDiffOn ℝ ∞ H₁ (Ioo (-r) r) ∧
      ContDiffOn ℝ ∞ M (Ioo (-r) r) ∧ (∀ x ∈ Ioo (-r) r, HasDerivAt H (F.density x) x) ∧
      (∀ x ∈ Ioo (-r) r, HasDerivAt H₁ (H x) x) ∧ (∀ x, M x + arcHeight ϱ a x * H x = h x) ∧
      M a = h a ∧ M (-a) = h (-a) ∧ ∀ x ∈ Icc (-a) a, M x ∈ Icc (h (-a)) (h a) := by
  have hr := hF.pos
  obtain ⟨H, hH, hH0, hH'⟩ := exists_primitive hr hF.contDiffOn_density
  obtain ⟨H₁, hH₁, -, hH₁'⟩ := exists_primitive hr hH
  have hsub : Ioo (-r) r ⊆ Ioo (-ϱ) ϱ := Ioo_subset_Ioo (by linarith [hF.lt_radius])
    hF.lt_radius.le
  have hA := (contDiffOn_arcHeight ϱ a).mono hsub
  have hh : ContDiffOn ℝ ∞ h (Ioo (-r) r) :=
    contDiffOn_of_hasDerivAt isOpen_Ioo (hF.contDiffOn_density.mul hA) hF.hasDerivAt
  set M : ℝ → ℝ := fun x => h x - arcHeight ϱ a x * H x
  have hM : ContDiffOn ℝ ∞ M (Ioo (-r) r) := hh.sub (hA.mul hH)
  have hM' (x : ℝ) (hx : x ∈ Ioo (-r) r) : HasDerivAt M (x * H x / √(ϱ ^ 2 - x ^ 2)) x := by
    refine ((hF.hasDerivAt x hx).sub ((hasDerivAt_arcHeight a (hsub hx)).mul
      (hH' x hx))).congr_deriv ?_
    ring
  have hsubI : Icc (-a) a ⊆ Ioo (-r) r := fun x hx =>
    ⟨by linarith [hx.1, hF.lt], hx.2.trans_lt hF.lt⟩
  have hHm : MonotoneOn H (Icc (-a) a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hH.continuousOn.mono hsubI)
      (fun x hx => (hH' x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [(hH' x (hsubI (interior_subset hx))).deriv]
        exact (hF.density_pos x (hsubI (interior_subset hx))).le
  have hMm : MonotoneOn M (Icc (-a) a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hM.continuousOn.mono hsubI)
      (fun x hx => (hM' x (hsubI (interior_subset hx))).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hM' x (hsubI hx')).deriv]
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    rcases le_total 0 x with h0 | h0
    · exact mul_nonneg h0 (hH0 ▸ hHm ⟨by linarith, ha.le⟩ hx' h0)
    · exact mul_nonneg_of_nonpos_of_nonpos h0 (hH0 ▸ hHm hx' ⟨by linarith, ha.le⟩ h0)
  have h1 : M a = h a := by simp [M, arcHeight]
  have h2 : M (-a) = h (-a) := by simp [M, arcHeight]
  refine ⟨H, H₁, M, hH, hH₁, hM, hH', hH₁', fun x => sub_add_cancel _ _, h1, h2, fun x hx => ?_⟩
  rw [← h1, ← h2]
  have haa : -a ≤ a := by linarith
  exact ⟨hMm (left_mem_Icc.2 haa) hx hx.1, hMm hx (right_mem_Icc.2 haa) hx.2⟩

/-- **Position and height of the strip at a fold.** -/
theorem IsFold.exists_potential (hF : F.IsFold L r b ϱ a ε h) (ha : 0 < a) : ∃ G : ℂ → ℂ,
    ContDiffOn ℝ ∞ G endStrip ∧ (∀ w ∈ endStrip, (G w).im ∈ Ioo (-r) (b + r)) ∧
    (∀ w ∈ endStrip, fderivWithin ℝ G endStrip w 1 +
        Complex.I * fderivWithin ℝ G endStrip w Complex.I =
      Complex.I * (F.slope (lensMap ϱ a w, 0) (deriv (lensMap ϱ a) w, 0) +
        Complex.I * F.slope (lensMap ϱ a w, 0) (Complex.I * deriv (lensMap ϱ a) w, 0))) ∧
    (∀ x : ℝ, (G x).im = 0 ∧
      (G (x + Real.pi * Complex.I)).im = h (lensMap ϱ a (x + Real.pi * Complex.I)).re) ∧
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ c : ℝ, IsExpDecaying σ fun w => G w - ((h (σ * a) / Real.pi : ℝ) * w + c) := by
  obtain ⟨H, H₁, M, hH, hH₁, hM, hH', hH₁', hMh, hMa, hMa', hMb⟩ := hF.exists_primitives ha
  obtain ⟨⟨U, hU, hUs, hd⟩, hbox, hlow, hup, -, hdec1, hdec2⟩ :=
    lensMap_spec ha (hF.lt.trans hF.lt_radius)
  set l := lensMap ϱ a with hl
  have hls : ContDiffOn ℝ ∞ l endStrip := ((hd.contDiffOn hU).restrict_scalars ℝ).mono hUs
  have hX (w : ℂ) (hw : w ∈ endStrip) : (l w).re ∈ Icc (-a) a := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hbox w hw).1
    exact ⟨h1.le, h2.le⟩
  have hsub : Icc (-a) a ⊆ Ioo (-r) r := fun x hx =>
    ⟨by linarith [hx.1, hF.lt], hx.2.trans_lt hF.lt⟩
  have hcomp {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) :
      ContDiffOn ℝ ∞ (fun w => f (l w).re) endStrip :=
    hf.comp (Complex.reCLM.contDiff.comp_contDiffOn hls) fun w hw => hsub (hX w hw)
  have hre {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}
      (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun w => (f w : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hσa {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : M (σ * a) = h (σ * a) ∧ σ * a ∈ Ioo (-r) r := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
      exact ⟨hMa, hsub (right_mem_Icc.2 (by linarith))⟩
    · rw [neg_one_mul]
      exact ⟨hMa', hsub (left_mem_Icc.2 (by linarith))⟩
  have hdec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IsExpDecaying σ fun w => l w - (σ * a : ℝ) := by
    rcases hσ with rfl | rfl
    · simpa using hdec1
    · simpa using hdec2
  have hls' (σ : ℝ) : ContDiffOn ℝ ∞ (fun w => l w - (σ * a : ℝ)) endStrip :=
    hls.sub contDiffOn_const
  -- functions of the first coordinate near an end
  have hV (σ : ℝ) : IsOpen {y : ℂ | σ * a + y.re ∈ Ioo (-r) r} :=
    isOpen_Ioo.preimage (continuous_const.add Complex.continuous_re)
  have h0V {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : (0 : ℂ) ∈ {y : ℂ | σ * a + y.re ∈ Ioo (-r) r} := by
    simpa using (hσa hσ).2
  have hVl (σ : ℝ) {w : ℂ} (hw : w ∈ endStrip) :
      l w - (σ * a : ℝ) ∈ {y : ℂ | σ * a + y.re ∈ Ioo (-r) r} := by
    simpa using hsub (hX w hw)
  have hVf (σ : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) :
      ContDiffOn ℝ ∞ (fun y : ℂ => f (σ * a + y.re)) {y : ℂ | σ * a + y.re ∈ Ioo (-r) r} :=
    hf.comp (contDiff_const.add Complex.reCLM.contDiff).contDiffOn fun y hy => hy
  have hMd : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsExpDecaying σ fun w => M (l w).re - h (σ * a) :=
    fun σ hσ => isExpDecaying_of_comp (hdec hσ) (hls' σ) (hV σ) (h0V hσ)
      (Φ := fun p => M (σ * a + p.2.re) - h (σ * a)) (R := 0)
      (((hVf σ hM).sub contDiffOn_const).comp contDiff_snd.contDiffOn fun p hp => hp.2)
      (by simp [(hσa hσ).1]) fun w hw _ => ⟨hVl σ hw, by simp⟩
  obtain ⟨g, hg, hgC, hgf, hge, hgd⟩ := exists_holomorphic_of_edge (hcomp hM)
    (c := fun σ => h (σ * a)) hMd (C := h a) fun w hw => by
      have h1 := hMb _ (hX w hw)
      have h2 := (abs_lt.1 (hF.abs_sub_lt (-a) (hsub (left_mem_Icc.2 (by linarith))))).1
      exact ⟨by linarith [h1.1, hF.lt_length, hF.pos], h1.2⟩
  refine ⟨fun w => H₁ (l w).re + Complex.I * ((l w).im * H (l w).re : ℝ) + g w, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hre (hcomp hH₁)).add (contDiffOn_const.mul
      (hre ((Complex.imCLM.contDiff.comp_contDiffOn hls).mul (hcomp hH))))).add hg
  · intro w hw
    have h1 := hbox w hw
    have h2 := abs_lt.1 (hF.abs_sub_lt _ (hsub (hX w hw)))
    have h3 := abs_lt.1 (hF.abs_sub_lt a (hsub (right_mem_Icc.2 (by linarith))))
    have h4 := abs_lt.1 (hF.abs_sub_lt (-a) (hsub (left_mem_Icc.2 (by linarith))))
    have h5 := hMb _ (hX w hw)
    have h6 : |(l w).im * H (l w).re| < r / 2 := by
      refine (?_ : |(l w).im * H (l w).re| ≤ |h (l w).re - M (l w).re|).trans_lt (abs_lt.2 ?_)
      · rw [← hMh (l w).re, add_sub_cancel_left, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg h1.2.1]
        exact h1.2.2.trans (le_abs_self _)
      · constructor <;> linarith [h5.1, h5.2]
    have h7 := abs_lt.1 h6
    have h8 := hgC w hw
    have h9 := hF.pos
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    constructor <;> linarith [h8.1, h8.2]
  · intro w hw
    have hx := hsub (hX w hw)
    have h1 := (hd.differentiableAt (hU.mem_nhds (hUs hw))).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun w => (l w).re) _ w := Complex.reCLM.hasFDerivAt.comp w h1
    have h3 : HasFDerivAt (fun w => (l w).im) _ w := Complex.imCLM.hasFDerivAt.comp w h1
    have h4 : HasFDerivAt (fun w => H (l w).re) _ w := (hH' _ hx).comp_hasFDerivAt w h2
    have h5 : HasFDerivAt (fun w => H₁ (l w).re) _ w := (hH₁' _ hx).comp_hasFDerivAt w h2
    have h6 : HasFDerivAt (fun w => ((H₁ (l w).re : ℝ) : ℂ)) _ w :=
      Complex.ofRealCLM.hasFDerivAt.comp w h5
    have h7 : HasFDerivAt (fun w => (((l w).im * H (l w).re : ℝ) : ℂ)) _ w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (h3.mul h4)
    have h8 : HasFDerivWithinAt (fun w => (H₁ (l w).re : ℂ) +
        Complex.I * ((l w).im * H (l w).re : ℝ) + g w) _ endStrip w :=
      (h6.add (h7.const_mul Complex.I)).hasFDerivWithinAt.add
        ((hg w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [h8.fderivWithin (uniqueDiffOn_endStrip w hw)]
    simp [slope]
    linear_combination hgf w hw + (H (l w).re * (deriv l w).re : ℂ) * Complex.I_sq
  · refine fun x => ⟨?_, ?_⟩
    · simp [(hge x).1, hlow]
    · have h1 := hMh (l (x + Real.pi * Complex.I)).re
      rw [← hup] at h1
      simp [(hge x).2]
      linarith
  · intro σ hσ
    obtain ⟨k, hk⟩ := hgd σ hσ
    have h1 : ContDiffOn ℝ ∞ (fun w => g w - ((h (σ * a) / Real.pi : ℝ) * w + k)) endStrip :=
      hg.sub ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    refine ⟨H₁ (σ * a) + k, isExpDecaying_of_comp (isExpDecaying_prodMk (hdec hσ) hk (hls' σ) h1)
      ((hls' σ).prodMk h1) ((hV σ).prod isOpen_univ) ⟨h0V hσ, mem_univ _⟩ (R := 0)
      (Φ := fun p => H₁ (σ * a + p.2.1.re) + Complex.I * (p.2.1.im * H (σ * a + p.2.1.re) : ℝ) -
        H₁ (σ * a) + p.2.2) ?_ (by simp) fun w hw _ => ⟨⟨hVl σ hw, mem_univ _⟩, ?_⟩⟩
    · exact ((((hre (hVf σ hH₁)).add (contDiffOn_const.mul
        (hre (Complex.imCLM.contDiff.contDiffOn.mul (hVf σ hH))))).sub contDiffOn_const).comp
          contDiff_snd.fst.contDiffOn fun p hp => hp.2.1).add contDiff_snd.snd.contDiffOn
    · simp
      ring

end LineFamily

end KnotContact

end
