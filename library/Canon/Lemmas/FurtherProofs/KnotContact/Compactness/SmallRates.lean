/-
Small maps that decay on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NeckRates

/-!
# Small rates on necks

Maps on necks of the strip that are uniformly small and decay exponentially with the distance from
the ends of the neck, are bounded by small multiples of exponential functions, at one half of the
rate.  If the first derivatives are, then so are the differences from the values in the middle.

## Main definition

* `KnotContact.Compactness.HasSmallRate`

## Main results

* `KnotContact.Compactness.HasRate.hasSmallRate`
* `KnotContact.Compactness.HasSmallRate.sub_middle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t t' : ℕ → ℝ} {θ r : ℝ}
  {f : ℕ → ℂ → F} {k : ℕ}

/-- On the necks the derivatives of order `k` of the maps `f n` are smaller and smaller multiples of
the exponential function with the rate `r`, from the depth `θ` on. -/
def HasSmallRate (t t' : ℕ → ℝ) (θ : ℝ) (f : ℕ → ℂ → F) (k : ℕ) (r : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ endStrip, θ ≤ neckDepth (t n) (t' n) w →
    ‖iteratedFDerivWithin ℝ k (f n) endStrip w‖ ≤ ε * Real.exp (-r * neckDepth (t n) (t' n) w)

theorem HasSmallRate.hasRate (h : HasSmallRate t t' θ f k r) : HasRate t t' θ f k r :=
  ⟨1, h 1 one_pos⟩

theorem HasSmallRate.mono {s : ℝ} (hθ : 0 < θ) (hrs : s ≤ r) (h : HasSmallRate t t' θ f k r) :
    HasSmallRate t t' θ f k s := fun ε hε => (h ε hε).mono fun _ hn w hw hd =>
  (hn w hw hd).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (neg_le_neg hrs) (hθ.le.trans hd))) hε.le)

/-- Small maps with a rate have a small rate. -/
theorem HasRate.hasSmallRate (h : HasRate t t' θ f k r) (h0 : HasSmallRate t t' θ f k 0) :
    HasSmallRate t t' θ f k (r / 2) := by
  obtain ⟨C, hC⟩ := h
  intro ε hε
  have hC0 : 0 < |C| + 1 := by positivity
  filter_upwards [hC, h0 (ε ^ 2 / (|C| + 1)) (by positivity)] with n hn hn' w hw hd
  have h1 := hn w hw hd
  have h2 := hn' w hw hd
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at h2
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 : (ε * Real.exp (-(r / 2) * neckDepth (t n) (t' n) w)) ^ 2 =
      ε ^ 2 / (|C| + 1) * ((|C| + 1) * Real.exp (-r * neckDepth (t n) (t' n) w)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (ε ^ 2 / (|C| + 1)), div_mul_cancel₀ _ hC0.ne']
    congr 2
    push_cast
    ring
  rw [h3, sq]
  refine mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    (norm_nonneg _) (by positivity)
  linarith [le_abs_self C]

/-- A map with exponentially small derivatives is exponentially near its value in the middle. -/
private theorem norm_sub_middle_le {f : ℂ → F} {t t' C : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ endStrip, θ ≤ neckDepth t t' w → DifferentiableWithinAt ℝ f endStrip w)
    (h : ∀ w ∈ endStrip, θ ≤ neckDepth t t' w →
      ‖fderivWithin ℝ f endStrip w‖ ≤ C * Real.exp (-r * neckDepth t t' w)) {w : ℂ}
    (hw : w ∈ endStrip) (hd : θ ≤ neckDepth t t' w) :
    ‖f w - f ((t + t') / 2 : ℝ)‖ ≤ C * (Real.pi + r⁻¹) * Real.exp (-r * neckDepth t t' w) := by
  have hπ := Real.pi_pos
  set d := neckDepth t t' w with hdw
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h w hw hd)) (Real.exp_pos _)
  -- down to the real line
  have h1 : ‖f w - f w.re‖ ≤ C * Real.exp (-r * d) * Real.pi := by
    have hconv : Convex ℝ (endStrip ∩ {z | z.re = w.re}) := by
      refine Convex.inter ?_ ?_
      · exact (convex_Icc (0 : ℝ) Real.pi).linear_preimage Complex.imLm
      · exact (convex_singleton w.re).linear_preimage Complex.reLm
    have h2 {z : ℂ} (hz : z ∈ endStrip ∩ {z | z.re = w.re}) : neckDepth t t' z = d := by
      simp only [hdw, neckDepth, hz.2.out]
    refine (hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := C * Real.exp (-r * d))
      (fun z hz => (hf z hz.1 (h2 hz ▸ hd)).hasFDerivWithinAt.mono inter_subset_left)
      (fun z hz => h2 hz ▸ h z hz.1 (h2 hz ▸ hd)) (x := (w.re : ℂ)) (y := w)
      ⟨by simpa [endStrip] using hπ.le, by simp⟩ ⟨hw, rfl⟩).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : w - w.re = w.im * Complex.I := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact hw.2
  -- along it to the middle
  have h2 : ‖f w.re - f ((t + t') / 2 : ℝ)‖ ≤ C * Real.exp (-r * d) * r⁻¹ := by
    obtain ⟨v, hv, l, hl, hm, hdepth⟩ : ∃ v : ℝ, |v| = 1 ∧ ∃ l : ℝ, 0 ≤ l ∧
        (t + t') / 2 = w.re + l * v ∧ ∀ s ∈ Icc 0 l, neckDepth t t' (w.re + s * v : ℝ) = d + s := by
      rcases le_total w.re ((t + t') / 2) with h3 | h3
      · refine ⟨1, abs_one, (t + t') / 2 - w.re, sub_nonneg.2 h3, by ring, fun s hs => ?_⟩
        rw [hdw, neckDepth, neckDepth, Complex.ofReal_re, min_eq_left (by linarith [hs.2]),
          min_eq_left (by linarith)]
        ring
      · refine ⟨-1, by simp, w.re - (t + t') / 2, sub_nonneg.2 h3, by ring, fun s hs => ?_⟩
        rw [hdw, neckDepth, neckDepth, Complex.ofReal_re, min_eq_right (by linarith [hs.2]),
          min_eq_right (by linarith)]
        ring
    have hmem (s : ℝ) : ((w.re + s * v : ℝ) : ℂ) ∈ endStrip := by simpa [endStrip] using hπ.le
    have hθ {s : ℝ} (hs : s ∈ Icc 0 l) : θ ≤ neckDepth t t' (w.re + s * v : ℝ) := by
      rw [hdepth s hs]
      linarith [hs.1]
    have hφ {s : ℝ} (hs : s ∈ Icc 0 l) : HasDerivAt (fun s : ℝ => f (w.re + s * v : ℝ))
        (fderivWithin ℝ f endStrip (w.re + s * v : ℝ) v) s := by
      have h3 : HasDerivAt (fun s : ℝ => ((w.re + s * v : ℝ) : ℂ)) v s := by
        simpa using (((hasDerivAt_id s).mul_const v).const_add w.re).ofReal_comp
      exact (hf _ (hmem s) (hθ hs)).hasFDerivWithinAt.comp_hasDerivAt s h3 (.of_forall hmem)
    have hB (s : ℝ) : HasDerivAt (fun s => C * r⁻¹ * (Real.exp (-r * d) - Real.exp (-r * (d + s))))
        (C * Real.exp (-r * (d + s))) s := by
      refine ((((((hasDerivAt_id s).const_add d).const_mul (-r)).exp).const_sub _).const_mul
        (C * r⁻¹)).congr_deriv ?_
      simp
      field_simp
    have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := l)
      (f := fun s : ℝ => f (w.re + s * v : ℝ) - f w.re)
      (fun s hs => ((hφ hs).sub_const _).continuousAt.continuousWithinAt)
      (fun s hs => ((hφ (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt) (by simp) hB
      (fun s hs => ?_) (right_mem_Icc.2 hl)
    · rw [← hm, norm_sub_rev] at h3
      refine h3.trans ?_
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) hC)
        (inv_pos.2 hr).le
      positivity
    · have h4 := h _ (hmem s) (hθ (Ico_subset_Icc_self hs))
      rw [hdepth s (Ico_subset_Icc_self hs)] at h4
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Complex.norm_real, Real.norm_eq_abs, hv, mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **Maps with small first derivatives** are near their values in the middle of the necks. -/
theorem HasSmallRate.sub_middle (hθ : 0 < θ) (hr : 0 < r)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (neck (t n) (t' n))) (h : HasSmallRate t t' θ f 1 r) :
    HasSmallRate t t' θ (fun n w => f n w - f n ((t n + t' n) / 2 : ℝ)) 0 r := by
  have hC : 0 < Real.pi + r⁻¹ := add_pos Real.pi_pos (inv_pos.2 hr)
  intro ε hε
  filter_upwards [h (ε / (Real.pi + r⁻¹)) (div_pos hε hC)] with n hn w hw hd
  rw [norm_iteratedFDerivWithin_zero]
  refine (norm_sub_middle_le (C := ε / (Real.pi + r⁻¹)) hr (fun z hz hzd => ?_)
    (fun z hz hzd => ?_) hw hd).trans_eq (by rw [div_mul_cancel₀ _ hC.ne'])
  · have hz' : 0 < neckDepth (t n) (t' n) z := hθ.trans_le hzd
    have h1 := (hf n).differentiableOn (by simp) z ⟨hz, hz'⟩
    rwa [neck, differentiableWithinAt_inter
      ((isOpen_lt continuous_const (continuous_neckDepth _ _)).mem_nhds hz')] at h1
  · rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip z hz)]
    exact hn z hz hzd

end KnotContact.Compactness
