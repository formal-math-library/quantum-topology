/-
Boundary values of holomorphic functions on a ring.
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Boundary values on a ring

A holomorphic function on the ring `1 < |w| < R` whose absolute value tends to `1` at the unit
circle and is greater elsewhere extends continuously to the unit circle.  By the three circles
theorem the logarithm of the absolute value is at most a multiple of the distance from the circle,
and so the derivative is bounded.

## Main results

* `FurtherNotions.SurfaceStrata.exists_continuousOn_collar`: the extension.
-/

open Complex Filter Set Metric
open scoped Topology NNReal

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- The three lines theorem: a function on the strip `0 < Re s < b` that is at most `M`, and at most
`1` in the limit on the left, grows at most exponentially from the left side on. -/
theorem norm_le_exp_re {a b M : ℝ} (ha : 0 < a) (hab : a < b) (hM : 1 ≤ M) {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (re ⁻¹' Ioo 0 b)) (hG : ∀ s : ℂ, s.re ∈ Ioo 0 b → ‖G s‖ ≤ M)
    (h1 : ∀ ε > 0, ∃ δ > 0, ∀ s : ℂ, s.re ∈ Ioo 0 δ → ‖G s‖ ≤ 1 + ε) {s : ℂ}
    (hs : s.re ∈ Ioc 0 a) : ‖G s‖ ≤ Real.exp (Real.log M / a * s.re) := by
  set c := Real.log M / a with hc
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg hM) ha.le
  let F : ℂ → ℂ := fun z => G z * exp (-(c * z))
  have hF (z : ℂ) : ‖F z‖ = ‖G z‖ * Real.exp (-(c * z.re)) := by
    simp [F, norm_exp]
  suffices h : ‖F s‖ ≤ 1 by
    rw [hF, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
    exact h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := h1 ε hε
  let t := min (s.re / 2) (δ / 2)
  have ht : 0 < t := lt_min (half_pos hs.1) (half_pos hδ)
  have hts : t < s.re := (min_le_left _ _).trans_lt (half_lt_self hs.1)
  have htδ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hle (z : ℂ) (hz : 0 ≤ z.re) : ‖F z‖ ≤ ‖G z‖ := by
    rw [hF]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hc0 hz
      linarith))
  refine PhragmenLindelof.vertical_strip (a := t) (b := a) (f := F) ?_ ?_ (fun z hz => ?_)
    (fun z hz => ?_) hts.le hs.2
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_preimage_re, closure_Ioo (hts.trans_le hs.2).ne]
    exact (hd.mono (preimage_mono (Icc_subset_Ioo ht hab))).mul (by fun_prop)
  · refine ⟨0, div_pos Real.pi_pos (sub_pos.2 (hts.trans_le hs.2)), 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound M (eventually_inf_principal.2 (.of_forall fun z hz => ?_))
    have hz0 : 0 < z.re := ht.trans hz.1
    simpa using (hle z hz0.le).trans (hG z ⟨hz0, hz.2.trans hab⟩)
  · exact (hle z (hz ▸ ht.le)).trans (h z (hz ▸ ⟨ht, htδ⟩))
  · rw [hF, hz, hc, div_mul_cancel₀ _ ha.ne', Real.exp_neg, Real.exp_log (by linarith)]
    have := hG z (hz ▸ ⟨ha, hab⟩)
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith

/-- A holomorphic function on a disc with values in a ring: its logarithmic derivative at the centre
is bounded. -/
theorem norm_deriv_le_of_ring {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {G : ℂ → ℂ} {s : ℂ}
    (hd : DifferentiableOn ℂ G (ball s r))
    (h1 : ∀ z ∈ ball s r, ‖G z‖ ∈ Icc 1 (Real.exp A)) :
    ‖deriv G s‖ ≤ 4 * A / r * ‖G s‖ := by
  have hs := mem_ball_self (x := s) hr
  have h0 : ∀ z ∈ ball s r, G z ≠ 0 := fun z hz h => by
    have := (h1 z hz).1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨F, hF⟩ := ((hd.deriv isOpen_ball).div hd h0).isExactOn_ball
  -- the primitive is a logarithm up to a constant
  have hconst : ∀ z ∈ ball s r, G z = G s * exp (F z - F s) := fun z hz => by
    have key : G z * exp (-F z) = G s * exp (-F s) := by
      refine (convex_ball s r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun z => G z * exp (-F z)) ?_ ?_ hz hs
      · exact hd.mul fun z hz => ((hF z hz).differentiableAt.neg.cexp).differentiableWithinAt
      · intro z hz
        have hGz := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have h : HasDerivAt (fun z => G z * exp (-F z)) 0 z := by
          refine (hGz.fun_mul (hF z hz).fun_neg.cexp).congr_deriv ?_
          rw [Pi.div_apply]
          field_simp [h0 z hz]
          ring
        rw [h.hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hz)]
        simp
    rw [sub_eq_add_neg, exp_add, mul_comm (exp (F z)), ← mul_assoc, ← key, mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, mul_one]
  have hre : ∀ z ∈ ball s r, (F z - F s).re ≤ A := fun z hz => by
    have h := congrArg norm (hconst z hz)
    rw [norm_mul, norm_exp] at h
    refine Real.exp_le_exp.1 (le_trans ?_ ((h1 z hz).2))
    rw [h]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (h1 s hs).1
  have hlip : ∀ᶠ z in 𝓝 s, ‖F z - F s‖ ≤ 4 * A / r * ‖z - s‖ := by
    filter_upwards [ball_mem_nhds s (half_pos hr)] with z hz
    have hz' : ‖z - s‖ < r / 2 := by simpa [dist_eq_norm] using hz
    have hmap : ∀ w ∈ ball (0 : ℂ) r, s + w ∈ ball s r := fun w hw => by
      simpa [dist_eq_norm] using hw
    have := borelCaratheodory_zero (f := fun w => F (s + w) - F s) (R := r) (z := z - s) hA
      (fun w hw => (((hF _ (hmap w hw)).comp_const_add s w).sub_const _).differentiableAt
        |>.differentiableWithinAt) (fun w hw => hre _ (hmap w hw)) hr
      (by simpa using hz'.trans (half_lt_self hr)) (by simp)
    simp only [add_sub_cancel] at this
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hr]
    have := norm_nonneg (z - s)
    have := mul_nonneg hA.le this
    nlinarith
  have h := (hF s hs).le_of_lip' (by positivity) hlip
  rwa [Pi.div_apply, norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 s hs))] at h

/-- The inner circle belongs to the closure of a ring. -/
theorem subset_closure_setOf_norm_mem {R : ℝ} :
    {w : ℂ | ‖w‖ ∈ Ico 1 R} ⊆ closure {w | ‖w‖ ∈ Ioo 1 R} := by
  intro w hw
  refine mem_closure_of_tendsto (f := fun t : ℝ => (t : ℂ) * w) (b := 𝓝[>] 1) ?_ ?_
  · have : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝 1) (𝓝 ((1 : ℝ) * w)) :=
      ((continuous_ofReal.mul continuous_const).tendsto 1)
    simpa using this.mono_left nhdsWithin_le_nhds
  · have hw0 : 0 < ‖w‖ := one_pos.trans_le hw.1
    filter_upwards [Ioo_mem_nhdsGT ((one_lt_div hw0).2 hw.2)] with t ht
    have ht0 : 0 < t := one_pos.trans ht.1
    change ‖(t : ℂ) * w‖ ∈ Ioo 1 R
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
    exact ⟨one_lt_mul_of_lt_of_le ht.1 hw.1, (lt_div_iff₀ hw0).1 ht.2⟩

/-- **Boundary values on a ring**: a bounded holomorphic function whose absolute value exceeds `1`
and tends to `1` at the inner circle extends continuously to that circle. -/
theorem exists_continuousOn_collar {R M : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g {w | ‖w‖ ∈ Ioo 1 R})
    (hg : ∀ w, ‖w‖ ∈ Ioo 1 R → ‖g w‖ ∈ Ioo 1 M)
    (h1 : ∀ ε > 0, ∃ δ > 1, ∀ w, ‖w‖ ∈ Ioo 1 δ → ‖g w‖ < 1 + ε) :
    ∃ f : ℂ → ℂ, ContinuousOn f {w | ‖w‖ ∈ Ico 1 R} ∧ EqOn f g {w | ‖w‖ ∈ Ioo 1 R} := by
  set L := Real.log R with hL
  have hL0 : 0 < L := Real.log_pos hR
  have hexp (s : ℂ) {b : ℝ} (hb : 1 < b) : ‖exp s‖ ∈ Ioo 1 b ↔ s.re ∈ Ioo 0 (Real.log b) := by
    rw [norm_exp, mem_Ioo, mem_Ioo, Real.one_lt_exp_iff, Real.lt_log_iff_exp_lt (by linarith)]
  let G : ℂ → ℂ := fun s => g (exp s)
  have hGd : DifferentiableOn ℂ G (re ⁻¹' Ioo 0 L) :=
    hd.comp differentiable_exp.differentiableOn fun s hs => (hexp s hR).2 hs
  have hGM (s : ℂ) (hs : s.re ∈ Ioo 0 L) : ‖G s‖ ∈ Ioo 1 M := hg _ ((hexp s hR).2 hs)
  have hM : 1 < M := by
    have := hGM ((L / 2 : ℝ) : ℂ) (by rw [ofReal_re]; exact ⟨half_pos hL0, half_lt_self hL0⟩)
    exact this.1.trans this.2
  set c := Real.log M / (L / 2) with hc
  have hc0 : 0 < c := div_pos (Real.log_pos hM) (half_pos hL0)
  have hgrow {s : ℂ} (hs : s.re ∈ Ioc 0 (L / 2)) : ‖G s‖ ≤ Real.exp (c * s.re) :=
    norm_le_exp_re (half_pos hL0) (half_lt_self hL0) hM.le hGd (fun s hs => (hGM s hs).2.le)
      (fun ε hε => by
        obtain ⟨δ, hδ, h⟩ := h1 ε hε
        exact ⟨Real.log δ, Real.log_pos hδ, fun s hs => (h _ ((hexp s hδ).2 hs)).le⟩) hs
  -- the derivative is bounded near the left side
  have hder {s : ℂ} (hs : s.re ∈ Ioo 0 (L / 4)) : ‖deriv G s‖ ≤ 8 * c * M := by
    have hball : ∀ z ∈ ball s s.re, z.re ∈ Ioo 0 (2 * s.re) := fun z hz => by
      have := (abs_re_le_norm (z - s)).trans_lt (by simpa [dist_eq_norm] using hz)
      rw [sub_re, abs_lt] at this
      constructor <;> linarith [this.1, this.2]
    have := norm_deriv_le_of_ring (G := G) hs.1 (A := c * (2 * s.re))
      (mul_pos hc0 (mul_pos two_pos hs.1))
      (hGd.mono fun z hz => ⟨(hball z hz).1, (hball z hz).2.trans (by linarith [hs.2])⟩)
      fun z hz => ⟨(hGM z ⟨(hball z hz).1, (hball z hz).2.trans (by linarith [hs.2])⟩).1.le,
        (hgrow ⟨(hball z hz).1, (hball z hz).2.le.trans (by linarith [hs.2])⟩).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hball z hz).2.le hc0.le))⟩
    refine this.trans ?_
    rw [show 4 * (c * (2 * s.re)) / s.re = 8 * c by
      have := hs.1.ne'
      field_simp
      ring]
    exact mul_le_mul_of_nonneg_left (hGM s ⟨hs.1, hs.2.trans (by linarith)⟩).2.le (by positivity)
  -- so the function extends to the left side
  obtain ⟨Gt, hGt, hGe⟩ := (((convex_Ioo 0 (L / 4)).linear_preimage
    reLm).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := ⟨8 * c * M, by positivity⟩)
      (fun s hs => ((hGd.differentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds
        ⟨hs.1, hs.2.trans (by linarith)⟩)).hasDerivAt).hasDerivWithinAt)
      fun s hs => hder hs).extend_finite_dimension
  refine ⟨extendFrom {w | ‖w‖ ∈ Ioo 1 R} g,
    continuousOn_extendFrom subset_closure_setOf_norm_mem fun x hx => ?_,
    extendFrom_extends hd.continuousOn⟩
  rcases hx.1.eq_or_lt with hx1 | hx1
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    let ℓ : ℂ → ℂ := fun w => log (w / x) + log x
    have hℓc : ContinuousAt ℓ x := by
      refine ContinuousAt.add ?_ continuousAt_const
      exact (continuousAt_id.div_const x).clog (by simp [hx0])
    have hℓ {w : ℂ} (hw : w ≠ 0) : exp (ℓ w) = w := by
      rw [exp_add, exp_log (div_ne_zero hw hx0), exp_log hx0, div_mul_cancel₀ _ hx0]
    refine ⟨Gt (ℓ x), Tendsto.congr' ?_
      ((hGt.continuous.continuousAt.comp hℓc).tendsto.mono_left nhdsWithin_le_nhds)⟩
    have hnear : {w : ℂ | ‖w‖ < Real.exp (L / 4)} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by
        change ‖x‖ < _
        rw [← hx1, Real.one_lt_exp_iff]
        linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with w hw hw'
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw.1)
    have hmem : (ℓ w).re ∈ Ioo 0 (L / 4) := by
      rw [← Real.log_exp (L / 4), ← hexp _ (by
        rw [Real.one_lt_exp_iff]
        linarith), hℓ hw0]
      exact ⟨hw.1, hw'⟩
    exact (hGe hmem).symm.trans (congrArg g (hℓ hw0))
  · exact ⟨g x, (hd.continuousOn.continuousAt (((isOpen_Ioo.preimage continuous_norm)).mem_nhds
      ⟨hx1, hx.2⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩

end FurtherNotions.SurfaceStrata
