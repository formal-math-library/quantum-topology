/-
Paths of maps of cross-sections with no twist are joined to the identity.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.SectionMap
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.TurnNumber
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Frames without twist

A path of maps of cross-sections that is the identity near both ends and whose framing direction
makes no turn is joined to the constant path by paths of the same kind, as the frames are turned
back and made orthogonal.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.exists_smooth_angle`: a smooth angle of a path without turns.
* `FieldTheoryResults.SurgeryHQFT.Exact.exists_frameHomotopy`: the homotopy.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- A continuous angle of a smooth path is smooth. -/
theorem contDiff_angle {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (h0 : ∀ t, W t ≠ 0) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (e : ∀ t, W t = ‖W t‖ * Complex.exp (θ t * Complex.I)) :
    ContDiff ℝ ∞ θ := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  set V : ℝ → ℂ := fun t => W t * Complex.exp (((-θ t₀ : ℝ) : ℂ) * Complex.I) with hV
  have hV' : ∀ t, V t = ‖W t‖ * Complex.exp ((θ t - θ t₀ : ℝ) * Complex.I) := fun t => by
    simp only [hV]
    conv_lhs => rw [e t]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hpi := Real.pi_pos
  have hev : ∀ᶠ t in 𝓝 t₀, θ t - θ t₀ ∈ Ioo (-Real.pi) Real.pi :=
    (hθ.sub continuous_const).continuousAt (Ioo_mem_nhds (by simp [hpi]) (by simp [hpi]))
  have hlog : θ =ᶠ[𝓝 t₀] fun t => θ t₀ + (Complex.log (V t)).im := by
    filter_upwards [hev] with t ht
    rw [Complex.log_im, hV' t, Complex.arg_real_mul _ (norm_pos_iff.2 (h0 t)),
      Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2]
    · ring
    · exact ⟨ht.1, by linarith [ht.2]⟩
  have hmem : V t₀ ∈ Complex.slitPlane := by
    rw [hV' t₀]
    simp [h0 t₀]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hlog
  exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp t₀
    (((Complex.contDiffAt_log hmem).restrict_scalars ℝ).comp t₀
      (hW.mul contDiff_const).contDiffAt))

/-- **A smooth angle without turns.**  A smooth path that is `1` outside `[δ, 1 - δ]` and makes no
turn has a smooth angle that is `0` there. -/
theorem exists_smooth_angle {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (h0 : ∀ t, W t ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (h1 : ∀ t ∉ Icc δ (1 - δ), W t = 1) (hm : IsTurnNumber W 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ∉ Icc δ (1 - δ), θ t = 0) ∧
      ∀ t, W t = ‖W t‖ * Complex.exp (θ t * Complex.I) := by
  obtain ⟨θ₀, hθ₀, hθ0, hθ1, hθe⟩ := hm
  let θ : ℝ → ℝ := fun t => θ₀ (projIcc (0 : ℝ) 1 zero_le_one t)
  have hθ : Continuous θ := by simp only [θ]; fun_prop
  have he : ∀ t, W t = ‖W t‖ * Complex.exp (θ t * Complex.I) := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [θ, projIcc_of_mem _ ht]
      exact (hθe t ht).2
    · have h : θ t = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · simp [θ, projIcc_of_le_left _ ht.le, hθ0]
        · simp [θ, projIcc_of_right_le _ ht.le, hθ1]
      have hout : t ∉ Icc δ (1 - δ) := fun h' => ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [h, h1 t hout]
  refine ⟨θ, contDiff_angle hW h0 hθ he, ?_, he⟩
  -- constant near both ends
  have hzero : ∀ (p : ℝ → ℝ), Continuous p → (∀ x, p x ∉ Icc δ (1 - δ)) →
      ∀ x y, θ (p x) = θ (p y) := fun p hp hpo => Lasagna.eq_of_cos_eq_one (hθ.comp hp) fun x => by
    have := congrArg Complex.re (he (p x))
    rw [h1 _ (hpo x)] at this
    simpa [Complex.exp_ofReal_mul_I_re] using this.symm
  intro t ht
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · have := hzero (fun x => min x (max t 0 / 2 + min t δ / 2)) (by fun_prop) (fun x h => ?_) t 0
    · have e0 : θ 0 = 0 := by simp [θ, hθ0]
      rcases le_or_gt t 0 with h' | h'
      · simp [θ, projIcc_of_le_left _ h', hθ0]
      · rw [max_eq_left h'.le, min_eq_left ht.le] at this
        simpa [min_eq_left h'.le, e0] using this
    · have : max t 0 < δ := max_lt ht hδ
      linarith [min_le_right x (max t 0 / 2 + min t δ / 2), min_le_right t δ, h.1]
  · have := hzero (fun x => max x (min t 1 / 2 + max t (1 - δ) / 2)) (by fun_prop) (fun x h => ?_) t 1
    · have e1 : θ 1 = 0 := by simp [θ, hθ1]
      rcases le_or_gt 1 t with h' | h'
      · simp [θ, projIcc_of_right_le _ h', hθ1]
      · rw [min_eq_left h'.le, max_eq_left ht.le] at this
        simpa [max_eq_left h'.le, e1] using this
    · have : 1 - δ < min t 1 := lt_min ht (by linarith)
      linarith [le_max_right x (min t 1 / 2 + max t (1 - δ) / 2), le_max_right t (1 - δ), h.2]

/-- A frame at the time `u` of the homotopy: turned by `u θ`, with the shifts scaled by `u`. -/
theorem sectionMinor_turned (α : ℝ) (r : ℝ) (v : ℂ) :
    sectionMinor (r * Complex.exp (α * Complex.I)) (Complex.exp (α * Complex.I) * v) =
      r * v.im := by
  have e := Real.sin_sq_add_cos_sq α
  simp only [sectionMinor, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  linear_combination (r * v.im) * e

/-- **Frames without twist.**  A path of maps of cross-sections that is the identity outside
`[δ, 1 - δ]`, keeps the orientation and makes no turn is homotopic to the identity through such
paths. -/
theorem exists_frameHomotopy {w w' : ℝ → ℂ} {b c : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw' : ContDiff ℝ ∞ w') (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ t, 0 < sectionMinor (w t) (w' t)) {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ t ∉ Icc δ (1 - δ), w t = 1 ∧ w' t = Complex.I ∧ b t = 0 ∧ c t = 0)
    (hm : IsTurnNumber w 0) :
    ∃ (W W' : ℝ → ℝ → ℂ) (B C : ℝ → ℝ → ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, (∀ t, 0 < sectionMinor (W u t) (W' u t)) ∧
        (∀ t ∉ Icc δ (1 - δ), W u t = 1 ∧ W' u t = Complex.I ∧ B u t = 0 ∧ C u t = 0) ∧
        ContDiff ℝ ∞ (W u) ∧ ContDiff ℝ ∞ (W' u) ∧ ContDiff ℝ ∞ (B u) ∧ ContDiff ℝ ∞ (C u)) ∧
      Continuous (fun p : ℝ × ℝ => W p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => W' p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => B p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => C p.1 p.2) ∧
      (∀ t, W 0 t = 1 ∧ W' 0 t = Complex.I ∧ B 0 t = 0 ∧ C 0 t = 0) ∧
      ∀ t, W 1 t = w t ∧ W' 1 t = w' t ∧ B 1 t = b t ∧ C 1 t = c t := by
  have h0 : ∀ t, w t ≠ 0 := fun t h => by simpa [sectionMinor, h] using hpos t
  obtain ⟨θ, hθ, hθe, hwθ⟩ := exists_smooth_angle hw h0 hδ (fun t ht => (hend t ht).1) hm
  let E : ℝ → ℝ → ℂ := fun u t => Complex.exp (((u * θ t : ℝ) : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun t => w' t * Complex.exp (((-θ t : ℝ) : ℂ) * Complex.I)
  let r : ℝ → ℝ → ℝ := fun u t => (1 - u) + u * ‖w t‖
  let W : ℝ → ℝ → ℂ := fun u t => r u t * E u t
  let W' : ℝ → ℝ → ℂ := fun u t => E u t * (((1 - u : ℝ) : ℂ) * Complex.I + (u : ℂ) * v t)
  have hinv : ∀ t, Complex.exp ((θ t : ℂ) * Complex.I) * v t = w' t := fun t => by
    simp only [v]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  have hv : ∀ t, 0 < (v t).im := fun t => by
    have h := hpos t
    rw [hwθ t, ← hinv t, sectionMinor_turned] at h
    exact pos_of_mul_pos_right h (norm_nonneg _)
  have hθc : Continuous θ := hθ.continuous
  have hwc := hw.continuous
  have hw'c := hw'.continuous
  have hbc := hb.continuous
  have hcc := hc.continuous
  refine ⟨W, W', fun u t => u * b t, fun u t => u * c t,
    fun u hu => ⟨fun t => ?_, fun t ht => ?_, ?_, ?_, contDiff_const.mul hb,
      contDiff_const.mul hc⟩, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun t => ⟨by simp [W, r, E], by simp [W', E], zero_mul _, zero_mul _⟩,
    fun t => ⟨?_, ?_, one_mul _, one_mul _⟩⟩
  · simp only [W, W', E, sectionMinor_turned]
    refine mul_pos ?_ ?_
    · rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [r]
      · simp only [r]
        nlinarith [norm_pos_iff.2 (h0 t), hu.2, mul_pos hu0 (norm_pos_iff.2 (h0 t))]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · nlinarith [hu.2, mul_pos hu0 (hv t)]
  · obtain ⟨e1, e2, e3, e4⟩ := hend t ht
    refine ⟨?_, ?_, by simp [e3], by simp [e4]⟩
    · simp [W, r, E, hθe t ht, e1]
    · simp [W', E, v, hθe t ht, e2, ← add_mul]
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
      (hw.norm ℝ h0)))).mul (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hθ)).mul contDiff_const))
  · exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hθ)).mul contDiff_const)).mul (contDiff_const.add (contDiff_const.mul
        (hw'.mul (Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp hθ.neg).mul contDiff_const)))))
  · simp only [W, r, E, sub_self, zero_add, one_mul]
    exact (hwθ t).symm
  · simp only [W', E, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
      one_mul]
    exact hinv t

end FieldTheoryResults.SurgeryHQFT.Exact

end
