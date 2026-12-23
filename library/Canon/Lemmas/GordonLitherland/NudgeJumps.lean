/-
Linking numbers of nudged loops as sums of jumps.
-/
import Canon.Lemmas.GordonLitherland.JumpProduct

/-!
# Linking with a nudged loop

Let a family of loops with weights have a potential `f` on the colour `C`, and let a loop `z` be
in `C` except for finitely many passages through points of the circles off the family.  The
linking number of the family with `z`, times `4π`, is the sum over the passages of minus the
direction times the jump of the potential.

## Main results

* `Knot.GordonLitherland.IsCrossingChart.eventually_passage`: the jump at one passage.
* `Knot.GordonLitherland.IsCrossingChart.eventually_passage_nudge`: the same for a nudged loop.
* `Knot.GordonLitherland.mul_sum_curveLinkingNumber_eq_sum_passages`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {F S X B C : Set E3} {φ : OpenPartialHomeomorph E3 E3} {p : ℝ} {Φ : E3 → AddCircle p}
  {f : E3 → ℝ} {g : ℝ}

/-- A curve in `C` that passes at time `τ` through a point of the circles, crossing the coordinate
plane `yₖ = 0`, goes from one quadrant to the opposite one. -/
theorem IsCrossingChart.eventually_passage (h : IsCrossingChart F S X B C φ)
    (hΦ : ContinuousOn Φ φ.source) (hg : IsQuadrantJump Φ f φ g) {z : ℝ → E3} (hz : Continuous z)
    {τ : ℝ} (hd : DifferentiableAt ℝ z τ) (hq : z τ ∈ φ.source) (hX : z τ ∈ X)
    (hC : ∀ᶠ t in 𝓝[≠] τ, z t ∈ C) {k : Fin 3} (hk : k = 0 ∨ k = 1)
    (hv : fderiv ℝ φ (z τ) (deriv z τ) k ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AddCircle.liftIncrease (fun t => Φ (z t)) (τ - s) (τ + s) -
        (f (z (τ + s)) - f (z (τ - s))) =
      -Real.sign (fderiv ℝ φ (z τ) (deriv z τ) k) * g := by
  set v := fderiv ℝ φ (z τ) (deriv z τ) k with hvdef
  have hu0 : φ (z τ) k = 0 := by
    obtain ⟨e0, e1⟩ := (h.mem_circles_iff _ hq).1 hX
    rcases hk with rfl | rfl <;> assumption
  have hdk : HasDerivAt (fun t => φ (z t) k) v τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_chart_comp h.mem_maximalAtlas hd hq)
  have hslope : ∀ᶠ t in 𝓝[≠] τ, 0 < v * ((t - τ) * φ (z t) k) := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hdk).const_mul v).eventually_const_lt
      (mul_self_pos.2 hv), self_mem_nhdsWithin] with t ht hne
    rw [slope_def_field, hu0, sub_zero] at ht
    have hne' : t - τ ≠ 0 := sub_ne_zero.2 hne
    have := mul_pos ht (mul_self_pos.2 hne')
    rw [show v * (φ (z t) k / (t - τ)) * ((t - τ) * (t - τ)) = v * ((t - τ) * φ (z t) k) by
      field_simp] at this
    exact this
  have hσ : Real.sign v = 1 ∨ Real.sign v = -1 := by
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact Or.inr (Real.sign_of_neg h1)
    · exact Or.inl (Real.sign_of_pos h1)
  have hnear : ∀ᶠ t in 𝓝[≠] τ, z t ∈ φ.source ∧
      0 < Real.sign v * ((t - τ) * φ (z t) 0) ∧ 0 < Real.sign v * ((t - τ) * φ (z t) 1) := by
    filter_upwards [hslope, hC,
      nhdsWithin_le_nhds (hz.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq))]
      with t hs htC hts
    refine ⟨hts, ?_⟩
    have hprod := (h.mem_colour_iff _ hts).1 htC
    have hsk : 0 < Real.sign v * ((t - τ) * φ (z t) k) := by
      rcases lt_or_gt_of_ne hv with h1 | h1
      · rw [Real.sign_of_neg h1]; nlinarith
      · rw [Real.sign_of_pos h1]; nlinarith
    have hsq : 0 < Real.sign v * ((t - τ) * φ (z t) 0) *
        (Real.sign v * ((t - τ) * φ (z t) 1)) := by
      have hne : t - τ ≠ 0 := fun h0 => by rw [h0, zero_mul, mul_zero] at hsk; exact hsk.false
      rw [show Real.sign v * ((t - τ) * φ (z t) 0) * (Real.sign v * ((t - τ) * φ (z t) 1)) =
        (Real.sign v * Real.sign v) * ((t - τ) * (t - τ)) * (φ (z t) 0 * φ (z t) 1) by ring]
      rcases hσ with e | e <;> rw [e] <;> nlinarith [mul_self_pos.2 hne]
    rcases hk with rfl | rfl
    · exact ⟨hsk, pos_of_mul_pos_right hsq hsk.le⟩
    · exact ⟨pos_of_mul_pos_left hsq hsk.le, hsk⟩
  have hplus : Tendsto (fun s : ℝ => τ + s) (𝓝[>] 0) (𝓝[≠] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 τ
      (add_zero τ)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
        simp [hs.ne']⟩
  have hminus : Tendsto (fun s : ℝ => τ - s) (𝓝[>] 0) (𝓝[≠] τ) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 0 τ
      (sub_zero τ)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
        simp [hs.ne']⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hz.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq))
  filter_upwards [hplus.eventually hnear, hminus.eventually hnear, Ioo_mem_nhdsGT hr]
    with s ⟨_, hb0, hb1⟩ ⟨_, ha0, ha1⟩ ⟨hs, hsr⟩
  rw [add_sub_cancel_left] at hb0 hb1
  rw [sub_sub_cancel_left] at ha0 ha1
  rw [hg.liftIncrease_eq h hΦ hz.continuousOn (fun t ht => hball ?_) hσ (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith)]
  · ring
  · rw [uIcc_of_le (by linarith), mem_Icc] at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **A passage of a nudged loop.** -/
theorem IsCrossingChart.eventually_passage_nudge (h : IsCrossingChart F S X B C φ)
    (hΦ : ContinuousOn Φ φ.source) (hg : IsQuadrantJump Φ f φ g) {x N : ℝ → E3} {τ : ℝ}
    (hx : Continuous x) (hN : Continuous N) (hdx : DifferentiableAt ℝ x τ)
    (hdN : DifferentiableAt ℝ N τ) (hq : x τ ∈ φ.source) (hX : x τ ∈ X) (hN0 : N τ = 0)
    (hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[≠] τ, x t + ε • N t ∈ C) {k : Fin 3}
    (hk : k = 0 ∨ k = 1) (hv : fderiv ℝ φ (x τ) (deriv x τ) k ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AddCircle.liftIncrease (fun t => Φ (x t + ε • N t)) (τ - s) (τ + s) -
        (f (x (τ + s) + ε • N (τ + s)) - f (x (τ - s) + ε • N (τ - s))) =
      -Real.sign (fderiv ℝ φ (x τ) (deriv x τ) k) * g := by
  set v : ℝ → ℝ := fun ε => fderiv ℝ φ (x τ) (deriv x τ + ε • deriv N τ) k with hvdef
  have hvc : Continuous v := by
    simp only [hvdef]
    fun_prop
  have hv0 : v 0 = fderiv ℝ φ (x τ) (deriv x τ) k := by simp [hvdef]
  have hsgn : ∀ᶠ ε in 𝓝 (0 : ℝ), v ε ≠ 0 ∧ Real.sign (v ε) = Real.sign (v 0) := by
    rcases lt_or_gt_of_ne (hv0.symm ▸ hv : v 0 ≠ 0) with h1 | h1
    · filter_upwards [(hvc.tendsto 0).eventually (gt_mem_nhds h1)] with ε hε
      exact ⟨hε.ne, by rw [Real.sign_of_neg hε, Real.sign_of_neg h1]⟩
    · filter_upwards [(hvc.tendsto 0).eventually (lt_mem_nhds h1)] with ε hε
      exact ⟨hε.ne', by rw [Real.sign_of_pos hε, Real.sign_of_pos h1]⟩
  filter_upwards [nhdsWithin_le_nhds hsgn, hC] with ε ⟨hne, hs⟩ hεC
  have hzτ : x τ + ε • N τ = x τ := by rw [hN0, smul_zero, add_zero]
  have hdz : deriv (fun t => x t + ε • N t) τ = deriv x τ + ε • deriv N τ :=
    (hdx.hasDerivAt.add (hdN.hasDerivAt.const_smul ε)).deriv
  have key := h.eventually_passage hΦ hg (z := fun t => x t + ε • N t) (hx.add (hN.const_smul ε))
    (hdx.add (hdN.const_smul ε)) (by rwa [hzτ]) (by rwa [hzτ]) hεC hk
    (by rw [hzτ, hdz]; exact hne)
  rwa [hzτ, hdz, show Real.sign (fderiv ℝ φ (x τ) (deriv x τ + ε • deriv N τ) k) =
    Real.sign (fderiv ℝ φ (x τ) (deriv x τ) k) from hv0 ▸ hs] at key

variable {J : Type*} [Fintype J] {w : J → ℤ} {a : J → ℝ → E3}

/-- **Linking with a loop that passes through the circles.** -/
theorem mul_sum_curveLinkingNumber_eq_sum_passages (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi)) {f : E3 → ℝ} (hCo : IsOpen C)
    (hf : IsPotentialOn C (angleSum w a) f) {z : ℝ → E3} (hz : ContDiff ℝ ∞ z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hoff : ∀ t, z t ∉ curveSupport a) (T : Finset ℝ)
    {a₀ : ℝ} (hT : ∀ τ ∈ T, τ ∈ Ioo a₀ (a₀ + 2 * Real.pi))
    (hzC : ∀ t ∈ Icc a₀ (a₀ + 2 * Real.pi), t ∉ T → z t ∈ C) {e : ℝ → ℝ}
    (he : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AddCircle.liftIncrease (fun t => angleSum w a (z t)) (τ - s) (τ + s) -
        (f (z (τ + s)) - f (z (τ - s))) = e τ) :
    4 * Real.pi * ∑ j, (w j : ℝ) * curveLinkingNumber (a j) z = ∑ τ ∈ T, e τ := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  have hzc := hz.continuous
  have hΦ : Continuous fun t => angleSum w a (z t) :=
    (continuousOn_angleSum (fun j => (ha j).of_le ENat.LEInfty.out) hp).comp_continuous hzc hoff
  rw [← liftIncrease_angleSum_eq_mul (fun j => (ha j).of_le ENat.LEInfty.out) hp
      (hz.of_le ENat.LEInfty.out) hzp hoff,
    ← AddCircle.liftIncrease_eq_sum_jumps (f := fun t => f (z t)) T Real.two_pi_pos.le
      hΦ.continuousOn (by simp only [hzp a₀]) hT (fun t ht htT => ?_) he]
  · have hper : Function.Periodic (fun t => angleSum w a (z t)) (2 * Real.pi) := fun t => by
      simp only [hzp t]
    have := AddCircle.liftIncrease_periodic hΦ hper 0 a₀
    rwa [zero_add] at this
  · have hev : ∀ᶠ s in 𝓝[Icc a₀ (a₀ + 2 * Real.pi)] t, z s ∈ C :=
      nhdsWithin_le_nhds (hzc.continuousAt.preimage_mem_nhds (hCo.mem_nhds (hzC t ht htT)))
    exact ⟨((hf.1.continuousAt (hCo.mem_nhds (hzC t ht htT))).comp
      hzc.continuousAt).continuousWithinAt, hev.mono fun s hs => hf.2 _ hs⟩

end Knot.GordonLitherland
