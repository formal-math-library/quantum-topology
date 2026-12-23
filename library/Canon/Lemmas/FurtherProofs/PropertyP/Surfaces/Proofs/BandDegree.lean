/-
The degree of the map across a band along a curve that crosses the core once.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.SideLift
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Graphs
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# Crossings of the core of a band

The imaginary part of the map across an annular band has near the core the sign opposite to the
height.  The map has degree `1` or `-1` along a closed curve that crosses the core once,
transversally.

## Main results

* `FurtherProofs.PropertyP.mul_im_phase_neg`
* `FurtherProofs.PropertyP.exists_hasDegree_dualMap`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand SimpleClosedCurve bandHeight)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (phase step)

/-- The step of a band lies above one half exactly for positive heights. -/
private theorem mul_step_pos {s : ℝ} (h : s ≠ 0) : 0 < s * (step s - 1 / 2) := by
  have key {s : ℝ} (h : 0 < s) : 1 / 2 < step s := by
    refine lt_of_le_of_ne ?_ (Ne.symm (mt Canon.Band.step_eq_half_iff.1 h.ne'))
    rw [← Canon.Band.step_eq_half_iff.2 rfl]
    exact Real.smoothTransition.monotone (by linarith)
  rcases lt_or_gt_of_ne h with h | h
  · have h1 := key (neg_pos.2 h)
    rw [Canon.Band.step_neg] at h1
    exact mul_pos_of_neg_of_neg h (by linarith)
  · exact mul_pos h (sub_pos.2 (key h))

/-- Near zero the imaginary part of the phase across a band has the sign opposite to the height. -/
theorem mul_im_phase_neg {s : ℝ} (h : |s| < 1 / 2) (h0 : s ≠ 0) : s * (phase s : ℂ).im < 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : 0 < step s := Real.smoothTransition.pos_of_pos (by linarith)
  have h4 : step s < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have h5 := mul_step_pos h0
  rw [phase, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases lt_or_gt_of_ne h0 with h | h
  · exact mul_neg_of_neg_of_pos h (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos, neg_of_mul_pos_right h5 h.le]))
  · rw [← Real.sin_sub_two_pi]
    exact mul_neg_of_pos_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, pos_of_mul_pos_right h5 h.le]))

/-- A function with a constant change over a period that takes whole values at one point of a
period only, growing there from negative to positive values, changes by one. -/
private theorem eq_one_of_crossing {δ : ℝ → ℝ} (hδ : Continuous δ) {k : ℤ}
    (hk : ∀ t, δ (t + 1) = δ t + k) {t₀ : ℝ} (hz : δ t₀ = 0)
    (h0 : ∀ t (n : ℤ), δ t = n → ∃ m : ℤ, t = t₀ + m)
    (hs : ∀ᶠ t in 𝓝[≠] t₀, 0 < (t - t₀) * δ t) : k = 1 := by
  have hsmall : ∀ᶠ t in 𝓝 t₀, |δ t| < 1 := by
    have h := hδ.tendsto t₀
    rw [hz] at h
    simpa using h.eventually (eventually_abs_sub_lt 0 one_pos)
  obtain ⟨t, ⟨h1, h2⟩, ht, ht'⟩ := ((hs.filter_mono (nhdsGT_le_nhdsNE t₀)).and
    (hsmall.filter_mono nhdsWithin_le_nhds) |>.and (Ioo_mem_nhdsGT (lt_add_one t₀))).exists
  obtain ⟨u, ⟨h3, h4⟩, hu, hu'⟩ := ((hs.filter_mono (nhdsLT_le_nhdsNE t₀)).and
    (hsmall.filter_mono nhdsWithin_le_nhds) |>.and (Ioo_mem_nhdsLT (sub_one_lt t₀))).exists
  have h5 : 0 < δ t := pos_of_mul_pos_right h1 (sub_pos.2 ht).le
  have h6 : δ u < 0 := neg_of_mul_pos_right h3 (sub_neg.2 hu').le
  have key (n : ℤ) : (n : ℝ) ∉ uIcc (δ t) (δ (u + 1)) := fun hn => by
    obtain ⟨w, hw, hwn⟩ := intermediate_value_uIcc hδ.continuousOn hn
    obtain ⟨m, rfl⟩ := h0 w n hwn
    have h7 := ordConnected_Ioo.uIcc_subset ⟨ht, ht'⟩ ⟨by linarith, by linarith⟩ hw
    have h8 : (0 : ℝ) < m := by linarith [h7.1]
    have h9 : (m : ℝ) < 1 := by linarith [h7.2]
    norm_cast at h8 h9
    omega
  rw [hk] at key
  refine le_antisymm (not_lt.1 fun h => key 1 (mem_uIcc.2 (.inl ?_)))
    (not_lt.1 fun h => key 0 (mem_uIcc.2 (.inr ?_)))
  · have h7 : (2 : ℝ) ≤ k := mod_cast h
    exact ⟨by simpa using (abs_lt.1 h2).2.le, by push_cast; linarith [(abs_lt.1 h4).1]⟩
  · have h7 : (k : ℝ) ≤ 0 := mod_cast Int.lt_add_one_iff.1 h
    exact ⟨by push_cast; linarith, by simpa using h5.le⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {e : ℝ × ℝ → S}

/-- **The map across a band has degree `1` or `-1` along a simple closed curve that crosses the core
once**, transversally. -/
theorem exists_hasDegree_dualMap [T2Space S] [IsManifold (𝓡 2) ∞ S] (he : IsAnnularBand (𝓡 2) e)
    {d : SimpleClosedCurve (𝓡 2) S} (htr : (he.parallel 0).IsTransverse d) {p : S}
    (hp : (he.parallel 0).range ∩ d.range = {p}) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ HasDegree (fun x => (dualMap e x : ℂ)) d k := by
  obtain ⟨k, θ, hθ, hk, hf⟩ := exists_hasDegree (f := fun x => (dualMap e x : ℂ)) (c := d)
    (he.contMDiff_dualMap.continuous.comp d.contMDiff_toFun.continuous) (fun _ => Circle.norm_coe _)
    d.periodic
  refine ⟨k, ?_, θ, hθ, hk, hf⟩
  obtain ⟨hpa, ⟨t₀, rfl⟩⟩ : p ∈ (he.parallel 0).range ∧ p ∈ d.range := hp.symm.subset rfl
  obtain ⟨hpe, hp0⟩ := he.mem_range_parallel_iff.1 hpa
  let h (t : ℝ) : ℝ := bandHeight e (d t)
  have hne : deriv h t₀ ≠ 0 := (he.isTransverse_parallel_iff d 0).1 htr t₀ hpe hp0
  have hder : HasDerivAt h (deriv h t₀) t₀ := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  -- the angle and the step of the height differ by a whole number
  have hstep (t : ℝ) (ht : d t ∈ range e) : ∃ m : ℤ, θ t - step (h t) = m := by
    obtain ⟨q, hq⟩ := ht
    refine CircleLattice.turn_eq_turn_iff.1 ((hf t).symm.trans ?_)
    show (dualMap e (d t) : ℂ) = Complex.exp (2 * Real.pi * step (bandHeight e (d t)) * Complex.I)
    rw [← hq, he.dualMap_apply, he.bandHeight_apply, phase, Circle.coe_exp]
    push_cast
    rfl
  have hnear : ∀ᶠ t in 𝓝 t₀, θ t - θ t₀ = step (h t) - 1 / 2 := by
    have h1 : ContinuousAt (fun t => θ t - step (h t)) t₀ := hθ.continuousAt.sub
      (Canon.Band.contDiff_step.continuous.continuousAt.comp hder.continuousAt)
    filter_upwards [h1.eventually (eventually_abs_sub_lt _ one_pos),
      (he.isOpen_range.preimage d.contMDiff_toFun.continuous).mem_nhds hpe] with t ht hte
    obtain ⟨m, hm⟩ := hstep t hte
    obtain ⟨n, hn⟩ := hstep t₀ hpe
    rw [hm, hn] at ht
    have h2 : m = n := by
      have h3 : |m - n| < 1 := mod_cast ht
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)
    rw [h2, ← hn, show h t₀ = 0 from hp0, Canon.Band.step_eq_half_iff.2 rfl] at hm
    linarith
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * deriv h t₀ := by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨-1, .inr rfl, by simpa using h⟩, ⟨1, .inl rfl, by simpa using h⟩]
  have hσσ : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : σ * k = 1 := by
    refine eq_one_of_crossing (δ := fun t => σ * (θ t - θ t₀)) (by fun_prop) (fun t => ?_)
      (t₀ := t₀) (by simp) (fun t n hn => ?_) ?_
    · rw [hk]
      push_cast
      ring
    · have h1 : dualMap e (d t) = dualMap e (d t₀) := Circle.ext <| (hf t).trans <|
        (CircleLattice.turn_eq_turn_iff.2 ⟨σ * n, by
          push_cast
          linear_combination (σ : ℝ) * hn - (θ t - θ t₀) * hσσ⟩).trans (hf t₀).symm
      exact d.injective_mod t₀ t (hp.subset ⟨he.dualMap_eq_exp_pi_iff.1
        (h1.trans (he.dualMap_eq_exp_pi_iff.2 hpa)), mem_range_self t⟩).symm
    · have h2 := (hasDerivAt_iff_tendsto_slope.1 hder).const_mul (σ : ℝ)
      filter_upwards [h2.eventually (eventually_gt_nhds hσ0), hnear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht1 ht2 ht3
      have h3 : t - t₀ ≠ 0 := sub_ne_zero.2 ht3
      rw [slope_def_field, show h t₀ = 0 from hp0, sub_zero] at ht1
      have h4 := mul_pos ht1 (mul_step_pos (s := h t) fun h0 => by simp [h0] at ht1)
      refine pos_of_mul_pos_left (b := (h t / (t - t₀)) ^ 2) (h4.trans_eq ?_) (sq_nonneg _)
      rw [ht2]
      field_simp
  rcases hσ with rfl | rfl <;> omega

end FurtherProofs.PropertyP
