/-
Solutions of a massive Cauchy-Riemann equation on discs and at the ends of a surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.MassiveEstimate
import Canon.Lemmas.FloerApplications.Taubes.Surface.StandardLoops

/-!
# The massive equation on discs and at ends

The equation `∂ₓ f + i ∂ᵧ f + r b f̄ = g` with a large mass `r` has solutions of the size of `g / r`
on discs on which the coefficient `b` changes little.  At the end of a surface it is an equation for
functions of period `i` with a turning coefficient `b`, and the same is true.

## Main results

* `FarFloer.Taubes.exists_massive_solution_disc`: solutions on a disc.
* `FarFloer.Taubes.exists_massive_solution_periodic`: periodic solutions.
-/

open Complex Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- A smooth function on an open set, cut off there. -/
theorem contDiff_cutoff_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ω) {u : ℂ → ℂ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiff ℝ ∞ fun z => χ z * u z := by
  have h : tsupport (fun z => χ z * u z) ⊆ tsupport χ :=
    closure_mono fun z hz h => hz (by simp [h])
  exact contMDiff_iff_contDiff.1 <| contMDiff_of_tsupport fun z hz => ContDiffAt.contMDiffAt <|
    (ofRealCLM.contDiff.comp hχ).contDiffAt.mul (hu.contDiffAt (hΩ.mem_nhds (hs (h hz))))

/-- **The massive equation on a disc** on which the coefficient changes little. -/
theorem exists_massive_solution_disc {Ω : Set ℂ} (hΩ : IsOpen Ω) {b : ℂ → ℂ}
    (hb : ContDiffOn ℝ ∞ b Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (h0 : b z₀ ≠ 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ Metric.closedBall z₀ (2 * ρ) ⊆ Ω ∧ ∀ r : ℝ, 0 < r → ∀ g : ℂ → ℂ,
      ContDiffOn ℝ ∞ g Ω → (∀ z ∈ Ω, g z ≠ 0 → z ∈ Metric.ball z₀ ρ) → ∀ B : ℝ,
        (∀ z ∈ Ω, ‖g z‖ ≤ B) → ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
          (∀ z ∈ Metric.closedBall z₀ (2 * ρ),
            fderiv ℝ f z 1 + I * fderiv ℝ f z I + r * b z * conj (f z) = b z * g z) ∧
              ∀ z, r * ‖f z‖ ≤ C * B := by
  obtain ⟨ε, C, hε, h⟩ := exists_massive_solution
  have hb0 : 0 < ‖b z₀‖ := norm_pos_iff.2 h0
  -- the disc
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ Ω ∧ ‖b z - b z₀‖ < min 1 ε * ‖b z₀‖ := by
    refine (hΩ.eventually_mem hz₀).and ?_
    have h2 := ((hb.contDiffAt (hΩ.mem_nhds hz₀)).continuousAt.sub_const (b z₀)).norm
    exact h2.eventually_lt_const (by simp only [sub_self, norm_zero]; positivity)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set ρ := δ / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  let χ : ContDiffBump z₀ := ⟨ρ, 2 * ρ, hρ0, by linarith⟩
  let χ' : ContDiffBump z₀ := ⟨2 * ρ, 3 * ρ, by positivity, by linarith⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b z₀ / ‖b z₀‖) two_pos
  have hc1 : ‖c‖ = 1 := by
    have h3 := congrArg norm hc
    rw [norm_pow, norm_div, norm_real, norm_norm, div_self hb0.ne'] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h3
  have hχ : tsupport χ ⊆ Ω := fun z hz => (h2 z (Metric.closedBall_subset_ball (by
    change 2 * ρ < δ
    linarith) (χ.tsupport_eq ▸ hz))).1
  have hχ' : tsupport χ' ⊆ Ω := fun z hz => (h2 z (Metric.closedBall_subset_ball (by
    change 3 * ρ < δ
    linarith) (χ'.tsupport_eq ▸ hz))).1
  refine ⟨ρ, 2 * C, hρ0, fun z hz => (h2 z (Metric.closedBall_subset_ball (by linarith) hz)).1,
    fun r hr g hg hgs B hB => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ hz₀)
  have hsupp (χ : ContDiffBump z₀) (u : ℂ → ℂ) : HasCompactSupport fun z => χ z * u z :=
    χ.hasCompactSupport.mono' fun z hz => subset_closure fun h => hz (by simp [h])
  have hmul (χ : ContDiffBump z₀) (hχ : χ.rOut ≤ δ) {u : ℂ → ℂ} {D : ℝ} (hD : 0 ≤ D)
      (hu : ∀ z ∈ Metric.ball z₀ δ, ‖u z‖ ≤ D) (z : ℂ) : ‖χ z * u z‖ ≤ D := by
    by_cases hz : z ∈ Metric.ball z₀ δ
    · rw [norm_mul, norm_real, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hu z hz)
    · rwa [χ.zero_of_le_dist (hχ.trans (not_lt.1 hz)), ofReal_zero, zero_mul, norm_zero]
  have h3 (z) : ‖χ' z * (b z / b z₀ - 1)‖ ≤ ε := by
    refine hmul χ' (by change 3 * ρ ≤ δ; linarith) (u := fun z => b z / b z₀ - 1) hε.le
      (fun z hz => ?_) z
    rw [div_sub_one h0, norm_div, div_le_iff₀ hb0]
    exact (h2 z hz).2.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le)
  obtain ⟨f, h4, h5, h6⟩ := h (r * ‖b z₀‖) (by positivity)
    (fun z => 1 + χ' z * (b z / b z₀ - 1))
    (contDiff_const.add (contDiff_cutoff_mul hΩ χ'.contDiff hχ'
      ((hb.div_const _).sub contDiffOn_const)))
    (by simpa using hsupp χ' fun z => b z / b z₀ - 1) (fun z => by simpa using h3 z)
    (fun z => χ z * (c⁻¹ * b z * g z))
    (contDiff_cutoff_mul hΩ χ.contDiff hχ ((contDiffOn_const.mul hb).mul hg)) (hsupp χ _)
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc1 ▸ one_pos)
  refine ⟨fun z => c * f z, contDiff_const.mul h4, fun z hz => ?_, fun z => ?_⟩
  · have h7 : fderiv ℝ (fun z => c * f z) z = c • fderiv ℝ f z :=
      fderiv_const_mul (h4.differentiable (by simp) z) c
    have h8 : χ' z = 1 := χ'.one_of_mem_closedBall hz
    have h9 : χ z * g z = g z := by
      by_cases h9 : g z = 0
      · rw [h9, mul_zero]
      · have hz' : z ∈ Ω := (h2 z (Metric.closedBall_subset_ball (by linarith) hz)).1
        rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hgs z hz' h9)), ofReal_one,
          one_mul]
    have hn : (‖b z₀‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
    have h10 : conj c * c = 1 := by rw [conj_mul', hc1]; simp
    have h11 : conj c * b z₀ = c * ‖b z₀‖ := by
      rw [eq_div_iff hn] at hc
      linear_combination -conj c * hc + c * ‖b z₀‖ * h10
    have h12 := h5 z
    rw [h8, ofReal_one, ofReal_mul] at h12
    rw [h7, map_mul]
    change c * fderiv ℝ f z 1 + I * (c * fderiv ℝ f z I) + _ = _
    linear_combination c * h12 + r * conj (f z) * (b z / b z₀) * h11 -
      r * conj (f z) * conj c * div_mul_cancel₀ (b z) h0 +
        b z * (χ z * g z) * mul_inv_cancel₀ hc0 + b z * h9
  · have h7 := h6 (2 * ‖b z₀‖ * B) (fun z => ?_) z
    · rw [norm_mul, hc1, one_mul]
      refine le_of_mul_le_mul_left ?_ hb0
      linarith
    · refine hmul χ (by change 2 * ρ ≤ δ; linarith) (u := fun z => c⁻¹ * b z * g z) (by positivity)
        (fun z hz => ?_) z
      rw [norm_mul, norm_mul, norm_inv, hc1, inv_one, one_mul]
      refine mul_le_mul ?_ (hB z (h2 z hz).1) (norm_nonneg _) (by positivity)
      have h7 := norm_le_norm_add_norm_sub' (b z) (b z₀)
      have h8 := mul_le_mul_of_nonneg_right (min_le_left 1 ε) hb0.le
      linarith [(h2 z hz).2]

/-- The turn at a point of an end has norm one. -/
theorem norm_turn (k : ℤ) (x : ℝ) : ‖exp (2 * Real.pi * k * x * I)‖ = 1 := by
  rw [← norm_exp_ofReal_mul_I (2 * Real.pi * k * x)]
  push_cast
  rfl

/-- The turns at two points of an end. -/
theorem norm_turn_sub_le (k : ℤ) (x y : ℝ) :
    ‖exp (2 * Real.pi * k * x * I) - exp (2 * Real.pi * k * y * I)‖ ≤
      2 * Real.pi * |k| * |x - y| := by
  have h : exp (2 * Real.pi * k * x * I) - exp (2 * Real.pi * k * y * I) =
      exp (2 * Real.pi * k * y * I) * (exp (I * ((2 * Real.pi * k * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_turn, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, Int.cast_abs]

/-- **The massive equation at an end** has bounded periodic solutions. -/
theorem exists_massive_solution_periodic (l : ℤ) : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → (∀ z, g (z + I) = g z) → ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) →
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ z, f (z + I) = f z) ∧
        (∀ z, fderiv ℝ f z 1 + I * fderiv ℝ f z I +
          r * exp (2 * Real.pi * l * z.im * I) * conj (f z) = g z) ∧ ∀ z, r * ‖f z‖ ≤ C * B := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_massive_estimate (2 * Real.pi * |l|)
  refine ⟨C, max r₀ (Real.pi * |l| + 1), by positivity, fun r hr g hg hgp B hB => ?_⟩
  obtain ⟨h1, h2, -⟩ := hasLoopIndex_conj l (r := r)
    ((lt_add_one _).trans_le ((le_max_right _ _).trans hr))
  obtain ⟨-, -, h3⟩ := exists_bounded_solution_potential h1.contDiff h1.periodic h1.inner_apply h2
  have he : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ) :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  obtain ⟨F, hF, ⟨B', hB'⟩, hFg⟩ := h3 (fun s t => g (s + t * I)) ⟨hg.comp he, fun s t => by
    rw [← hgp (s + t * I)]; congr 1; push_cast; ring⟩ ⟨B, fun s t => hB _⟩
  have hf : ContDiff ℝ ∞ fun z : ℂ => F z.re z.im :=
    hF.smooth.comp (reCLM.contDiff.prodMk imCLM.contDiff)
  have hfe (z : ℂ) : fderiv ℝ (fun z : ℂ => F z.re z.im) z 1 +
      I * fderiv ℝ (fun z : ℂ => F z.re z.im) z I +
        r * exp (2 * Real.pi * l * z.im * I) * conj (F z.re z.im) = g z := by
    have h4 := cylinderOperator_plane
      (S := fun z => (r * exp (2 * Real.pi * l * z.im * I)) • (conjCLE : ℂ →L[ℝ] ℂ))
      (s := z.re) (t := z.im) (hf.differentiable (by simp) _)
    have h5 := congrFun (congrFun hFg z.re) z.im
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, re_add_im] at h4 h5
    exact h4.symm.trans h5
  refine ⟨fun z => F z.re z.im, hf, fun z => ?_, hfe, ?_⟩
  · simpa using hF.periodic z.re z.im
  · refine h r ((le_max_left _ _).trans hr) (fun z => exp (2 * Real.pi * l * z.im * I)) _ ?_
      (fun z => ⟨?_, ?_, ?_⟩) hf ⟨B', fun z => hB' _ _⟩ B fun z => ?_
    · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).mul contDiff_const).cexp
    · rw [norm_turn]
      norm_num
    · rw [norm_turn]
      norm_num
    · refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun w =>
        (norm_turn_sub_le l _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [← sub_im]
      exact abs_im_le_norm _
    · exact (congrArg norm (hfe z)).trans_le (hB z)

end FarFloer.Taubes
