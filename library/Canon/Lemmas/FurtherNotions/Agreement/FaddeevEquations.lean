/-
The functional equations of Faddeev's quantum dilogarithm.
-/
import Canon.Lemmas.Checks.StateIntegral.FaddeevProduct
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevUnique
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Values and functional equations of the quantum dilogarithm

The value of `Complex.faddeevPhiC` at the origin, its functional equations for `x ↦ -x` and for the
translation by `i b`, and its behaviour at the poles, for all parameters `b` with `Re b > 0`.

## Main results

* `FurtherNotions.faddeevPhiC_zero`, `FurtherNotions.faddeevPhiC_mul_neg`, `FurtherNotions.faddeevPhiC_add`.
* `FurtherNotions.tendsto_norm_faddeevPhiC`: the values at a pole tend to infinity.
-/

open Complex Filter Topology

open scoped Real

namespace FurtherNotions

variable {b x : ℂ}

/-- For a fixed parameter the function is holomorphic away from the poles. -/
theorem differentiableAt_faddeevPhiC_right (hb : 0 < b.re)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹)) :
    DifferentiableAt ℂ (faddeevPhiC b) x :=
  (differentiableAt_faddeevPhiC hb hx).comp (f := fun y : ℂ => (b, y)) x
    ((differentiableAt_const b).prodMk differentiableAt_id)

/-- The value at the origin. -/
theorem faddeevPhiC_zero (hb : 0 < b.re) :
    faddeevPhiC b 0 = exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 24) := by
  have hne {a : ℂ} (ha : 0 < a.re) := ne_dilogPole (x := 0) ha (dilogPole_im_pos ha)
  refine (convex_halfSpace_re_gt 0).isPreconnected.eq_of_sq_eq (f := fun a => faddeevPhiC a 0)
    (g := fun a : ℂ => exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 24)) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (fun _ => exp_ne_zero _) (y := 1) (by simp) ?_ hb
  · exact (ContinuousAt.comp (f := fun a : ℂ => (a, (0 : ℂ))) (differentiableAt_faddeevPhiC ha
      (hne ha)).continuousAt (by fun_prop)).continuousWithinAt
  · have := ne_zero_of_re_pos ha
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 2 this))
  · have := AndersenKashaev.faddeevPhiC_mul_neg ha 0
    simp only [ofReal_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, exp_zero, mul_one] at this
    simp only [Pi.pow_apply]
    rw [sq, this, ← exp_nat_mul]
    ring_nf
  · rw [← ofReal_one, AndersenKashaev.faddeevPhiC_ofReal one_pos, StateIntegral.faddeevPhi_zero
      one_pos, ofReal_one]

/-- The functional equation for `x ↦ -x`, where neither point is a pole. -/
theorem faddeevPhiC_mul_neg (hb : 0 < b.re) (h0 : faddeevPhiC b x ≠ 0) :
    faddeevPhiC b x * faddeevPhiC b (-x) = exp (π * I * x ^ 2) * faddeevPhiC b 0 ^ 2 := by
  have h1 := FurtherTheorems.StateIntegral.inv_faddeevPhiC hb x
  rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)),
    inv_mul_eq_iff_eq_mul₀ h0] at h1
  rw [← h1, faddeevPhiC_zero hb, ← exp_nat_mul, mul_comm]
  ring_nf

/-- The functional equation for the translation by `i b`. -/
theorem faddeevPhiC_add (hb : 0 < b.re)
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹))
    (hx' : ∀ m n : ℕ, x + I * b ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹)) :
    (1 - exp (2 * π * I * b ^ 2) * exp (2 * π * b * (x - dilogPole b))) *
      faddeevPhiC b (x + I * b) = faddeevPhiC b x := by
  set U : Set ℂ := {x | ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹)} with hU
  have hUo : IsOpen U := isOpen_ne_dilogPole hb
  have hUc : Uᶜ.Countable := by
    refine (Set.countable_range fun k : ℕ × ℕ =>
      dilogPole b + k.1 * (I * b) + k.2 * (I * b⁻¹)).mono fun y hy => ?_
    simp only [hU, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hy
    obtain ⟨m, n, e⟩ := hy
    exact ⟨(m, n), e.symm⟩
  have hb0 := ne_zero_of_re_pos hb
  have hb' := AndersenKashaev.inv_re_pos hb
  set V : Set ℂ := U ∩ (· + I * b) ⁻¹' U with hV
  have hVo : IsOpen V := hUo.inter (hUo.preimage (by fun_prop))
  have hVp : IsPreconnected V := by
    have : Vᶜ.Countable := by
      rw [hV, Set.compl_inter, ← Set.preimage_compl]
      exact hUc.union (hUc.preimage_of_injOn (add_left_injective _).injOn)
    simpa using (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [rank_real_complex]; exact Nat.one_lt_ofNat) this).isPreconnected
  have hfac (y : ℂ) : 1 - exp (2 * π * I * b ^ 2) * exp (2 * π * b * (y - dilogPole b)) =
      1 + exp (2 * π * b * (y + b / 2 * I)) := by
    rw [← exp_add, show 2 * π * I * b ^ 2 + 2 * π * b * (y - dilogPole b) =
      2 * π * b * (y + b / 2 * I) - π * I by
        rw [dilogPole]
        linear_combination (-(π : ℂ) * I) * mul_inv_cancel₀ hb0, exp_sub, exp_pi_mul_I]
    ring
  have him : (b / 2 * I).im = b.re / 2 := by simp
  have h0 : -(b / 2 * I) ∈ V := by
    refine ⟨ne_dilogPole hb ?_, ?_⟩
    · rw [neg_im, him, dilogPole_im]
      linarith
    · rw [Set.mem_preimage, show -(b / 2 * I) + I * b = b / 2 * I by ring]
      exact ne_dilogPole hb (by rw [him, dilogPole_im]; linarith)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := V)
    (f := fun y => (1 - exp (2 * π * I * b ^ 2) * exp (2 * π * b * (y - dilogPole b))) *
      faddeevPhiC b (y + I * b)) (g := faddeevPhiC b)
    (DifferentiableOn.analyticOnNhd (fun y hy => ?_) hVo)
    (DifferentiableOn.analyticOnNhd (fun y hy =>
      (differentiableAt_faddeevPhiC_right hb hy.1).differentiableWithinAt) hVo) hVp h0 ?_ ⟨hx, hx'⟩
  · exact (DifferentiableAt.mul (by fun_prop) (DifferentiableAt.comp (f := fun y : ℂ => y + I * b) y
      (differentiableAt_faddeevPhiC_right hb hy.2) (by fun_prop))).differentiableWithinAt
  · have : ∀ᶠ y in 𝓝 (-(b / 2 * I)), |(y + b / 2 * I).im| < b⁻¹.re / 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
        rw [neg_add_cancel, zero_im, abs_zero]
        linarith)
    filter_upwards [this] with y hy
    have := (AndersenKashaev.faddeevPhiC_sub_half hb).1 hy
    rw [hfac]
    rw [show y + b / 2 * I - b / 2 * I = y by ring,
      show y + b / 2 * I + b / 2 * I = y + I * b by ring] at this
    exact this.symm

/-- At a pole the absolute values tend to infinity. -/
theorem tendsto_norm_faddeevPhiC (hb : 0 < b.re) (m n : ℕ) :
    Tendsto (fun x => ‖faddeevPhiC b x‖) (𝓝[≠] (dilogPole b + m * (I * b) + n * (I * b⁻¹)))
      atTop := by
  set p := dilogPole b + m * (I * b) + n * (I * b⁻¹) with hp
  have hw := AndersenKashaev.width_pos hb
  have him : 0 < p.im := by
    have := AndersenKashaev.inv_re_pos hb
    rw [im_dilogPole_add]
    positivity
  set U : Set ℂ := {x | -(AndersenKashaev.width b / 2) < x.im}
  have hd : AnalyticOnNhd ℂ (fun x => (faddeevPhiC b x)⁻¹) U :=
    DifferentiableOn.analyticOnNhd (fun y hy => ((FaddeevPhi.differentiableAt_inv hb hy).comp
      (f := fun x : ℂ => (b, x)) y (by fun_prop)).differentiableWithinAt)
      (isOpen_lt continuous_const continuous_im)
  have hpU : p ∈ U := show -(AndersenKashaev.width b / 2) < p.im by linarith
  have hne : ∀ᶠ x in 𝓝[≠] p, (faddeevPhiC b x)⁻¹ ≠ 0 := by
    refine (hd p hpU).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    have h1 := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt _).isPreconnected hpU h (x := 0)
      (show -(AndersenKashaev.width b / 2) < (0 : ℂ).im by simpa using half_pos hw)
    exact exp_ne_zero _ ((faddeevPhiC_zero hb).symm.trans (inv_eq_zero.1 h1))
  have h0 : (faddeevPhiC b p)⁻¹ = 0 :=
    inv_eq_zero.2 ((faddeevPhiC_eq_zero_iff hb).2 (Or.inl ⟨m, n, hp⟩))
  simpa [Function.comp_def] using tendsto_norm_inv_nhdsNE_zero_atTop.comp (tendsto_nhdsWithin_iff.2
    ⟨h0 ▸ (hd p hpU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hne⟩)

end FurtherNotions
