/-
Arguments of functions without zeros on the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricZeros
import Mathlib.Analysis.Complex.Convex

/-!
# Arguments over the half plane

A continuous function without zeros on the closed half plane, with a limit at infinity that is not
zero, has a continuous argument with one limit at infinity.

## Main result

* `KnotContact.hasTurn_zero_of_forall_ne_zero`
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

/-- The half plane without a half disc about zero is connected. -/
theorem isPreconnected_upperHalf_far {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {z : ℂ | z ∈ upperHalf ∧ R < ‖z‖} := by
  have h : IsPreconnected (Ioi R ×ˢ Icc 0 π) := isPreconnected_Ioi.prod isPreconnected_Icc
  convert h.image (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    exact ⟨(‖z‖, z.arg), ⟨hzR, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : 0 < r := hR.trans_lt hr
    refine ⟨?_, ?_⟩
    · simpa [upperHalf, Complex.exp_ofReal_mul_I_im] using
        mul_nonneg hr0.le (Real.sin_nonneg_of_mem_Icc hθ)
    · simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr

/-- **A continuous function without zeros on the half plane**, with a limit that is not zero, makes
no turn along the boundary. -/
theorem hasTurn_zero_of_forall_ne_zero {f : ℂ → ℂ} {l : ℂ} (hf : ContinuousOn f upperHalf)
    (h0 : ∀ z ∈ upperHalf, f z ≠ 0) (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l))
    (hl0 : l ≠ 0) : HasTurn (fun s : ℝ => f s) 0 := by
  obtain ⟨ℓ, hℓ, he⟩ := Complex.exists_continuousOn_log_of_starConvex (A := upperHalf) (a₀ := 0)
    ((convex_halfSpace_im_ge 0).starConvex (by simp)) (by simp [upperHalf]) hf h0
  have hψ : ContinuousOn (fun z => (ℓ z).im) upperHalf := Complex.continuous_im.comp_continuousOn hℓ
  have harg {z : ℂ} (hz : z ∈ upperHalf) : HasArg (f z) (ℓ z).im :=
    ⟨Real.exp (ℓ z).re, Real.exp_pos _, by
      rw [← he z hz, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]⟩
  have hs (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  -- far out the function is near its limit
  have hl1 : Tendsto (fun z => l⁻¹ * f z) (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 1) := by
    simpa [hl0] using hl.const_mul l⁻¹
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧
      ∀ z ∈ upperHalf, R < ‖z‖ → l⁻¹ * f z ∈ Complex.slitPlane := by
    have h1 := hl1 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact (mem_inf_principal.1 h1) 0
    exact ⟨max R 0, le_max_right _ _, fun z hz h2 =>
      hR (by simpa using (le_max_left _ _).trans_lt h2) hz⟩
  let V : Set ℂ := {z | z ∈ upperHalf ∧ R < ‖z‖}
  have hV : IsPreconnected V := isPreconnected_upperHalf_far hR0
  have hg : ContinuousOn (fun z => l⁻¹ * f z) V := continuousOn_const.mul (hf.mono fun _ h => h.1)
  have hχ : ContinuousOn (fun z => (l⁻¹ * f z).arg + l.arg) V := fun z hz =>
    (ContinuousAt.comp_continuousWithinAt (f := fun z => l⁻¹ * f z)
      (Complex.continuousAt_arg (hR z hz.1 hz.2)) (hg z hz)).add continuousWithinAt_const
  have hχ' {z : ℂ} (hz : z ∈ V) : HasArg (f z) ((l⁻¹ * f z).arg + l.arg) := by
    simpa [hl0, mul_right_comm] using
      (HasArg.arg (Complex.slitPlane_ne_zero (hR z hz.1 hz.2))).mul (.arg hl0)
  have hR1 : ((R + 1 : ℝ) : ℂ) ∈ V := ⟨hs _, by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact lt_add_one R⟩
  have key {s : ℝ} (h : R < |s|) : (ℓ s).im = (l⁻¹ * f s).arg +
      ((ℓ (R + 1 : ℝ)).im - (l⁻¹ * f (R + 1 : ℝ)).arg) := by
    have := HasArg.sub_eq_sub hV (hψ.mono fun _ h => h.1) hχ (fun z hz => harg hz.1) (fun z => hχ')
      hR1 (y := s) ⟨hs s, by simpa using h⟩
    linarith
  have hlim {F : Filter ℝ} (hF : Tendsto (fun s : ℝ => |s|) F atTop) :
      Tendsto (fun s : ℝ => (ℓ s).im) F (𝓝 ((ℓ (R + 1 : ℝ)).im - (l⁻¹ * f (R + 1 : ℝ)).arg)) := by
    have h1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp
      (hl1.comp (tendsto_ofReal_cocompact hF))
    rw [Complex.arg_one] at h1
    simpa using (h1.add_const _).congr' ((hF.eventually_gt_atTop R).mono fun s h => (key h).symm)
  refine ⟨fun s => (ℓ s).im, hψ.comp_continuous Complex.continuous_ofReal hs, fun s => harg (hs s),
    _, hlim tendsto_abs_atBot_atTop, ?_⟩
  rw [add_zero]
  exact hlim tendsto_abs_atTop_atTop

end KnotContact

end
