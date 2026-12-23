/-
Solutions of linear evolution equations with symmetric operators decay.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential decay

Let `v' = D(t) v` with symmetric operators `D(t)`, not necessarily bounded, which change slowly for
late times and have a gap around zero.  Then `|v|²` satisfies `m'' ≥ c² m`, so it decays
exponentially or grows without bound.

## Main results

* `FurtherProofs.MonopoleKnot.exists_le_exp_of_deriv2`: the differential inequality.
* `FurtherProofs.MonopoleKnot.exists_norm_le_exp`: the decay of solutions.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function with `m'' ≥ c² m` for late times decays exponentially if its means stay bounded. -/
theorem exists_le_exp_of_deriv2 {m m' m'' : ℝ → ℝ} (hm : ∀ t, HasDerivAt m (m' t) t)
    (hm' : ∀ t, HasDerivAt m' (m'' t) t) {c R : ℝ} (hc : 0 < c)
    (h : ∀ t, R ≤ t → c ^ 2 * m t ≤ m'' t) {C : ℝ} (hC : ∀ t, R ≤ t → ∫ s in t..t + 1, m s ≤ C) :
    ∃ A, ∀ t, R ≤ t → m t ≤ A * Real.exp (-c * t) := by
  set f : ℝ → ℝ := fun t => m' t + c * m t
  have hexp : ∀ a t : ℝ, HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * a) t :=
    fun a t => by simpa using ((hasDerivAt_id t).const_mul a).exp
  have hfd : ∀ t, HasDerivAt f (m'' t + c * m' t) t := fun t => (hm' t).add ((hm t).const_mul c)
  have hf' : ∀ t, HasDerivAt (fun s => Real.exp (-c * s) * f s)
      (Real.exp (-c * t) * (m'' t - c ^ 2 * m t)) t := fun t =>
    ((hexp (-c) t).mul (hfd t)).congr_deriv (by simp only [f]; ring)
  have hg : ∀ t, HasDerivAt (fun s => Real.exp (c * s) * m s) (Real.exp (c * t) * f t) t := fun t =>
    ((hexp c t).mul (hm t)).congr_deriv (by simp only [f]; ring)
  have hmono : MonotoneOn (fun s => Real.exp (-c * s) * f s) (Ici R) :=
    monotoneOn_of_deriv_nonneg (convex_Ici R) (fun t _ => (hf' t).continuousAt.continuousWithinAt)
      (fun t _ => (hf' t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hf' t).deriv]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (h t (interior_subset ht)))
  have hle : ∀ t, R ≤ t → f t ≤ 0 := by
    by_contra! hpos
    obtain ⟨t₀, ht₀, h0⟩ := hpos
    set k := Real.exp (-c * t₀) * f t₀
    have hk : 0 < k := mul_pos (Real.exp_pos _) h0
    have hG : ∀ t, HasDerivAt (fun s => Real.exp (c * s) * m s - k / (2 * c) * Real.exp (2 * c * s))
        (Real.exp (2 * c * t) * (Real.exp (-c * t) * f t - k)) t := fun t => by
      refine ((hg t).sub ((hexp (2 * c) t).const_mul (k / (2 * c)))).congr_deriv ?_
      have e1 : Real.exp (2 * c * t) * Real.exp (-c * t) = Real.exp (c * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e2 : k / (2 * c) * (Real.exp (2 * c * t) * (2 * c)) = k * Real.exp (2 * c * t) := by
        field_simp
      rw [e2]
      linear_combination -f t * e1
    have hGm : MonotoneOn (fun s => Real.exp (c * s) * m s - k / (2 * c) * Real.exp (2 * c * s))
        (Ici t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici t₀)
        (fun t _ => (hG t).continuousAt.continuousWithinAt)
        (fun t _ => (hG t).differentiableAt.differentiableWithinAt) fun t ht => by
          have ht' : t₀ ≤ t := interior_subset ht
          rw [(hG t).deriv]
          exact mul_nonneg (Real.exp_pos _).le
            (sub_nonneg.2 (hmono (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans ht')) ht'))
    set a := Real.exp (c * t₀) * m t₀ - k / (2 * c) * Real.exp (2 * c * t₀)
    have hlow : ∀ t, t₀ ≤ t → k / (2 * c) * Real.exp (c * t) + a * Real.exp (-c * t) ≤ m t :=
      fun t ht => by
        have h1 : a ≤ Real.exp (c * t) * m t - k / (2 * c) * Real.exp (2 * c * t) :=
          hGm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
        have e1 : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        have e2 : Real.exp (-c * t) * Real.exp (2 * c * t) = Real.exp (c * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c * t)).le
        linear_combination h2 + m t * e1 - k / (2 * c) * e2
    have hlim : Tendsto m atTop atTop := by
      refine tendsto_atTop_mono' _ ((eventually_ge_atTop t₀).mono hlow) ?_
      refine Tendsto.atTop_add (C := 0) ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop hc)).const_mul_atTop (by positivity)) ?_
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul a
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (C + 1))
    have h1 := hC (max t₁ R) (le_max_right _ _)
    have hmc : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
    have h2 := intervalIntegral.integral_mono_on (μ := volume) (a := max t₁ R) (b := max t₁ R + 1)
      (f := fun _ => C + 1) (g := m) (by linarith) intervalIntegrable_const
      (hmc.intervalIntegrable _ _) fun s hs => ht₁ s ((le_max_left _ _).trans hs.1)
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h2
    linarith
  have hanti : AntitoneOn (fun s => Real.exp (c * s) * m s) (Ici R) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R) (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hg t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hle t (interior_subset ht))
  refine ⟨Real.exp (c * R) * m R, fun t ht => ?_⟩
  have h1 := hanti (mem_Ici.2 le_rfl) ht ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : ℝ → Module.End ℝ S}
  (hD : ∀ t, (D t).IsSymmetric) {v : ℝ → S} (hv : ∀ t, HasDerivAt v (D t (v t)) t)

include hD hv

/-- The second derivative of a solution of `v' = D(t) v`, if the symmetric operators `D(t)` change
with a bounded rate. -/
theorem le_inner_deriv2 {t : ℝ} {w : S} (hw : HasDerivAt (fun s => D s (v s)) w t) {ε : ℝ}
    (hε : ∀ᶠ s in 𝓝 t, ∀ u, ‖D s u - D t u‖ ≤ ε * |s - t| * ‖u‖) :
    ‖D t (v t)‖ ^ 2 - ε * ‖v t‖ ^ 2 ≤ ⟪w, v t⟫ := by
  have h1 : Tendsto (fun s => D s (v t)) (𝓝 t) (𝓝 (D t (v t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hε.mono fun s hs => hs (v t)) ?_
    have h : Continuous fun s : ℝ => ε * |s - t| * ‖v t‖ := by fun_prop
    simpa using h.tendsto t
  have h2 := ((hasDerivAt_iff_tendsto_slope.1 (hv t)).inner (h1.mono_left nhdsWithin_le_nhds)
    (𝕜 := ℝ)).sub_const (ε * ‖v t‖ ^ 2)
  have h3 := (hasDerivAt_iff_tendsto_slope.1 hw).inner
    (tendsto_const_nhds (x := v t) (f := 𝓝[≠] t)) (𝕜 := ℝ)
  rw [real_inner_self_eq_norm_sq] at h2
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [nhdsWithin_le_nhds hε, self_mem_nhdsWithin] with s hs hne
  have h0 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
  have e1 : ⟪slope (fun s => D s (v s)) t s, v t⟫ - ⟪slope v t s, D s (v t)⟫ =
      (s - t)⁻¹ * ⟪v t, D s (v t) - D t (v t)⟫ := by
    simp only [slope_def_module, real_inner_smul_left, inner_sub_left, inner_sub_right, hD s (v s),
      hD t (v t) (v t)]
    ring
  have h4 : |(s - t)⁻¹ * ⟪v t, D s (v t) - D t (v t)⟫| ≤ ε * ‖v t‖ ^ 2 := by
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ h0]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hs (v t))
      (norm_nonneg _)).trans_eq (by ring))
  linarith [neg_le_of_abs_le h4]

/-- **Solutions of `v' = D(t) v` decay** if their means stay bounded, the symmetric operators `D(t)`
change slowly for late times and they have a gap around zero. -/
theorem exists_norm_le_exp (hv' : ∀ t, DifferentiableAt ℝ (fun s => D s (v s)) t) {c : ℝ}
    (hc : 0 < c) (hgap : ∀ᶠ t in atTop, ∀ u, c * ‖u‖ ≤ ‖D t u‖)
    (hslow : ∀ ε > 0, ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, ∀ u, ‖D s u - D t u‖ ≤ ε * |s - t| * ‖u‖) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ C) :
    ∃ A, ∀ t, 0 ≤ t → ‖v t‖ ≤ A * Real.exp (-(c / 2) * t) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hgap.and (hslow (c ^ 2) (by positivity)))
  have h1 : ∀ t, HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * ⟪v t, D t (v t)⟫) t := fun t =>
    (hv t).norm_sq
  have h2 : ∀ t, HasDerivAt (fun s => 2 * ⟪v s, D s (v s)⟫)
      (2 * (⟪deriv (fun s => D s (v s)) t, v t⟫ + ‖D t (v t)‖ ^ 2)) t := fun t =>
    (((hv t).inner ℝ (hv' t).hasDerivAt).const_mul 2).congr_deriv (by
      rw [real_inner_self_eq_norm_sq, real_inner_comm])
  have h3 : ∀ t, max R 0 ≤ t →
      c ^ 2 * ‖v t‖ ^ 2 ≤
        2 * (⟪deriv (fun s => D s (v s)) t, v t⟫ + ‖D t (v t)‖ ^ 2) := fun t ht => by
    obtain ⟨h4, h5⟩ := hR t ((le_max_left _ _).trans ht)
    have h6 := le_inner_deriv2 hD hv (hv' t).hasDerivAt h5
    have h7 := pow_le_pow_left₀ (by positivity) (h4 (v t)) 2
    rw [mul_pow] at h7
    linarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖v t‖)]
  obtain ⟨A, hA⟩ := exists_le_exp_of_deriv2 h1 h2 hc h3 (C := C)
    fun t ht => hC t ((le_max_right _ _).trans ht)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    hvc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, le_max_right _ _⟩)
  refine ⟨√|A| + B * Real.exp (c / 2 * max R 0), fun t ht => ?_⟩
  rw [add_mul]
  rcases le_total (max R 0) t with h4 | h4
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (abs_nonneg A), ← Real.exp_nat_mul]
    refine ((hA t h4).trans (mul_le_mul_of_nonneg_right (le_abs_self A)
      (Real.exp_pos _).le)).trans_eq ?_
    congr 2
    push_cast
    ring
  · refine le_add_of_nonneg_of_le (by positivity) ((hB t ⟨ht, h4⟩).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hB0 (Real.one_le_exp ?_)
    nlinarith

end FurtherProofs.MonopoleKnot
