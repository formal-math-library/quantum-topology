/-
Functions on a half disc whose values are turned along the edge.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RealEdges

/-!
# Functions on a neck with a push

Let a function on a half disc about a point of an edge become holomorphic, where it is large, when
it is turned by the angle of the push, and let its square be real on the edge, up to a constant
factor.  Then it is bounded by its values on the arc, up to a factor which depends only on the
length of the push and on the ratio of the radii of the disc and the neck.

## Main result

* `SymplecticKhovanov.exists_norm_le_of_neckPush`
-/

open Set Filter Topology Complex SeidelSmith
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- On the edge of the half disc the push is the cut-off. -/
private theorem neckPush_mul_I {a : ℝ} (ha : 0 < a) (r y : ℝ) :
    neckPush a r (y * I) = neckCutoff a r y := by
  rw [neckPush]
  obtain hy | hy := le_or_gt y 0
  · have h1 : (y * I : ℂ).im / ‖(y * I : ℂ)‖ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simpa) (norm_nonneg _)
    rw [neckCutoff_of_le ha (by linarith : y ≤ a / 2),
      Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · have h1 : ‖(y * I : ℂ)‖ = y := by simp [abs_of_pos hy]
    have h2 : (y * I : ℂ).im = y := by simp
    rw [h1, h2, div_self hy.ne', Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- The cut-off of a large neck falls slowly. -/
private theorem exists_hasDerivAt_neckCutoff : ∃ C, 0 ≤ C ∧ ∀ {a r : ℝ}, 0 < a → 0 < r → ∀ y,
    ∃ d, HasDerivAt (neckCutoff a r) d y ∧ -(C / r) ≤ d := by
  obtain ⟨D, hD⟩ := FloerAnalysis.GLUA.exists_bound_deriv_smoothTransition
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have h0 (x) : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg
  have hs (x) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  refine ⟨2 * D, by positivity, fun {a r} ha hr y => ⟨_, ((hs _).comp y
    ((((hasDerivAt_id y).const_mul 2).div_const a).sub_const 1)).mul ((hs _).comp y
      ((((hasDerivAt_id y).const_mul 2).div_const r).const_sub 2)), ?_⟩⟩
  simp only [Function.comp_apply, id]
  have h1 := mul_nonneg (mul_nonneg (h0 (2 * y / a - 1)) (by positivity : 0 ≤ 2 * 1 / a))
    (Real.smoothTransition.nonneg (2 - 2 * y / r))
  have h2 : Real.smoothTransition (2 * y / a - 1) *
      (deriv Real.smoothTransition (2 - 2 * y / r) * (2 * 1 / r)) ≤ D * (2 * 1 / r) :=
    (mul_le_of_le_one_left (mul_nonneg (h0 _) (by positivity))
      (Real.smoothTransition.le_one _)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hD _)) (by positivity))
  have h3 : D * (2 * 1 / r) = 2 * D / r := by ring
  linarith

/-- A function whose square is real along an edge, up to a constant factor, does not turn there. -/
private theorem isTurning_of_im_sq {f : ℂ → ℂ} {e z : ℂ} (he : e ≠ 0) (h0 : f z ≠ 0)
    (hf : ContinuousAt (fun y : ℝ => f (z.re + y * I)) z.im)
    (h : ∀ᶠ y : ℝ in 𝓝 z.im, (e * f (z.re + y * I) ^ 2).im = 0) : IsTurning f 1 0 z := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e two_pos
  have hc : c ≠ 0 := ne_zero_pow two_ne_zero he
  have h1 : ∀ᶠ y : ℝ in 𝓝 z.im,
      (c * f (z.re + y * I)).re = 0 ∨ (c * f (z.re + y * I)).im = 0 := h.mono fun y hy => by
    rw [← mul_pow, sq, mul_im] at hy
    exact mul_eq_zero.1 (by linarith)
  have h2 := hf.const_mul c
  have hz : c * f (z.re + z.im * I) ≠ 0 := by simp [re_add_im, hc, h0]
  by_cases h3 : (c * f (z.re + z.im * I)).re = 0
  · have h4 : (c * f (z.re + z.im * I)).im ≠ 0 := fun h4 => hz (Complex.ext h3 h4)
    refine isTurning_of_im_eq_zero hf (mul_ne_zero I_ne_zero hc) h0 ?_
    filter_upwards [h1, (continuous_im.continuousAt.comp h2).eventually_ne h4] with y hy hy'
    rw [mul_assoc, I_mul_im]
    exact hy.resolve_right hy'
  · refine isTurning_of_im_eq_zero hf hc h0 ?_
    filter_upwards [h1, (continuous_re.continuousAt.comp h2).eventually_ne h3] with y hy hy'
      using hy.resolve_left hy'

/-- **Functions on a neck with a push.**  On a half disc of radius `ρ` about a point of the edge let
the function `ζ`, where it is larger than `R`, be holomorphic after a turn by the angle of the push,
which may depend on its modulus, and let its square be real on the edge, up to a constant factor.
If it is at most `R` on the arc, it is at most `R` times a factor that `σ * ρ / r` bounds. -/
theorem exists_norm_le_of_neckPush : ∃ c : ℝ, ∀ {a r ρ σ R : ℝ} {l : ℝ → ℝ} {e : ℂ} {ζ : ℂ → ℂ},
    0 < a → 0 < r → 0 ≤ σ → 0 ≤ R → ContDiff ℝ ∞ l → (∀ x, l x ∈ Icc 0 1) → e ≠ 0 →
    ContDiffOn ℝ ∞ ζ {z | 0 ≤ z.re ∧ ‖z‖ ≤ ρ} →
    (∀ z : ℂ, 0 < z.re → ‖z‖ < ρ → R < ‖ζ z‖ → DifferentiableAt ℂ
      (fun z => exp ((σ * neckPush a r z ^ 2 * l ‖ζ z‖ : ℝ) * I) * ζ z) z) →
    (∀ z : ℂ, z.re = 0 → ‖z‖ < ρ → R < ‖ζ z‖ → (e * ζ z ^ 2).im = 0) →
    (∀ z : ℂ, 0 ≤ z.re → ‖z‖ = ρ → ‖ζ z‖ ≤ R) →
    ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → ‖ζ z‖ ≤ R * Real.exp (c * (σ * ρ / r)) := by
  obtain ⟨C, hC, hcut⟩ := exists_hasDerivAt_neckCutoff
  refine ⟨2 * C, fun {a r ρ σ R l e ζ} ha hr hσ hR hl hl' he hζ hol hedge harc z hz hzρ => ?_⟩
  set K : Set ℂ := {z | 0 ≤ z.re ∧ ‖z‖ ≤ ρ} with hK
  set f : ℂ → ℂ := fun z => exp ((σ * neckPush a r z ^ 2 * l ‖ζ z‖ : ℝ) * I) * ζ z with hf
  have hnorm (z) : ‖f z‖ = ‖ζ z‖ := by rw [hf, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hKc : IsCompact K := by
    have h1 : K = {z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall 0 ρ := by
      ext
      simp [hK]
    exact h1 ▸ (isCompact_closedBall 0 ρ).inter_left (isClosed_le continuous_const continuous_re)
  have hpush : ContDiff ℝ ∞ (neckPush a r) := contDiff_neckPush ha
  have hfc : ContinuousOn f K := by
    have h1 : ContinuousOn (fun z => σ * neckPush a r z ^ 2 * l ‖ζ z‖) K :=
      (continuous_const.mul (hpush.continuous.pow 2)).continuousOn.mul
        (hl.continuous.comp_continuousOn hζ.continuousOn.norm)
    exact ((continuous_ofReal.comp_continuousOn h1).mul continuousOn_const).cexp.mul
      hζ.continuousOn
  have hκ (y) : ∃ d, HasDerivAt (fun y => -(σ * neckCutoff a r y ^ 2)) d y ∧
      d ≤ 2 * C * σ / r := by
    obtain ⟨d, hd, hle⟩ := hcut ha hr y
    refine ⟨_, ((hd.fun_pow 2).const_mul σ).neg, ?_⟩
    obtain ⟨h1, h2⟩ := neckCutoff_mem (a := a) (r := r) (x := y)
    have h3 : neckCutoff a r y * -d ≤ C / r :=
      (mul_le_mul_of_nonneg_left (by linarith : -d ≤ C / r) h1).trans
        (mul_le_of_le_one_left (by positivity) h2)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * σ)
    have h5 : 2 * σ * (C / r) = 2 * C * σ / r := by ring
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    linarith
  -- the points near one where the function is large
  have hnear {w : ℂ} (hw : w ∈ K) (hlt : R < ‖f w‖) :
      ∀ᶠ v in 𝓝[{v : ℂ | 0 ≤ v.re}] w, v ∈ K ∧ ‖v‖ < ρ ∧ R < ‖ζ v‖ := by
    rw [hnorm] at hlt
    have h1 : ‖w‖ < ρ := hw.2.lt_of_ne fun h => hlt.not_ge (harc w hw.1 h)
    have h2 : ∀ᶠ v in 𝓝[{v : ℂ | 0 ≤ v.re}] w, 0 ≤ v.re ∧ ‖v‖ < ρ :=
      eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_lt_const h1))
    filter_upwards [h2, (((hζ.continuousOn w hw).norm.mono_of_mem_nhdsWithin
      (h2.mono fun v hv => ⟨hv.1, hv.2.le⟩)).eventually_const_lt hlt)] with v hv hv'
      using ⟨⟨hv.1, hv.2.le⟩, hv.2, hv'⟩
  refine (hnorm z).symm.trans_le ((norm_le_of_isTurning (κ := fun y => -(σ * neckCutoff a r y ^ 2))
    (l := l) (b := ρ) hKc hfc hR (by positivity : 0 ≤ 2 * C * σ / r)
    (fun w hw => (re_le_norm w).trans hw.2) (fun y => (hκ y).choose_spec.1.differentiableAt)
    (fun y => (hκ y).choose_spec.1.deriv.trans_le (hκ y).choose_spec.2)
    (hl.differentiable (by simp)) hl' (fun w hw hlt => ?_) ⟨hz, hzρ⟩).trans ?_)
  · have h1 := hnear hw hlt
    obtain h2 | h2 := hw.1.lt_or_eq
    · have h3 : {v : ℂ | 0 < v.re} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_re).mem_nhds h2
      have h4 : {v : ℂ | 0 ≤ v.re} ∈ 𝓝 w := mem_of_superset h3 fun v (hv : 0 < v.re) => hv.le
      rw [nhdsWithin_eq_nhds.2 h4] at h1
      exact .inl (h1.and h3 |>.mono fun v hv => ⟨hv.1.1, hol v hv.2 hv.1.2.1 hv.1.2.2⟩)
    rw [← h2]
    refine .inr ⟨h1.mono fun v hv => hv.1, ?_, ?_⟩
    · -- it is holomorphic up to the edge
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h1
      have h4 : interior (Metric.ball w δ ∩ {v : ℂ | 0 ≤ v.re}) =
          Metric.ball w δ ∩ {v : ℂ | 0 < v.re} := by
        rw [interior_inter, Metric.isOpen_ball.interior_eq, interior_setOfPred_le_re]
      have h5 : ContDiffOn ℝ ∞ ζ (Metric.ball w δ ∩ {v : ℂ | 0 ≤ v.re}) :=
        hζ.mono fun v hv => (h3 hv).1
      have h6 : ContDiffOn ℝ ∞ f (Metric.ball w δ ∩ {v : ℂ | 0 ≤ v.re}) :=
        ((ofRealCLM.contDiff.comp_contDiffOn (((hpush.pow 2).const_smul σ).contDiffOn.mul
          (hl.comp_contDiffOn (h5.norm ℝ fun v hv =>
            norm_pos_iff.1 (hR.trans_lt (h3 hv).2.2))))).mul contDiffOn_const).cexp.mul h5
      refine (differentiableWithinAt_of_interior ((convex_ball w δ).inter
        (convex_halfSpace_re_ge 0)) ?_ (h6.of_le (by simp)) ⟨Metric.mem_ball_self hδ, hw.1⟩
          ?_).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
            (Metric.ball_mem_nhds w hδ)) self_mem_nhdsWithin)
      · rw [h4]
        exact ⟨w + (δ / 2 : ℝ), by simp [abs_of_pos hδ, hδ], by simp [← h2, hδ]⟩
      · rw [h4]
        filter_upwards [self_mem_nhdsWithin] with v hv
        have h7 := h3 ⟨hv.1, (show 0 < v.re from hv.2).le⟩
        exact hol v hv.2 h7.2.1 h7.2.2
    · -- the edge turns with the push
      have h3 : Tendsto (fun y : ℝ => (w.re + y * I : ℂ)) (𝓝 w.im) (𝓝[{v : ℂ | 0 ≤ v.re}] w) :=
        tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) _ _ (re_add_im w),
          .of_forall fun y => by simp [← h2]⟩
      have h4 : ContinuousAt (fun y : ℝ => ζ (w.re + y * I)) w.im := by
        rw [ContinuousAt, re_add_im]
        exact Tendsto.comp ((hζ.continuousOn w hw).mono_of_mem_nhdsWithin
          (h1.mono fun v hv => hv.1)) h3
      obtain ⟨c, hc⟩ := isTurning_of_im_sq he (norm_pos_iff.1 (hR.trans_lt (hnorm w ▸ hlt))) h4
        ((h3.eventually h1).mono fun y hy => hedge _ (by simp [← h2]) hy.2.1 hy.2.2)
      refine ⟨c, hc.mono fun y hy => ?_⟩
      have h5 : neckPush a r (w.re + y * I) = neckCutoff a r y := by
        rw [← h2, ofReal_zero, zero_add, neckPush_mul_I ha]
      simp only [Pi.zero_apply, mul_zero, ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
        mul_one] at hy
      rw [hnorm, hf]
      beta_reduce
      rw [h5]
      nth_rw 2 [hy]
      push_cast
      ring_nf
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hR
    calc 2 * C * σ / r * (ρ - z.re) ≤ 2 * C * σ / r * ρ := by
          gcongr
          linarith
      _ = 2 * C * (σ * ρ / r) := by ring

end SymplecticKhovanov

end
