/-
Parameters in which the height is affine near the whole heights.
-/
import Canon.Lemmas.Knot.SumPrinciple.LevelShift
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Seam parameters

The height along a component of a link of the solid torus is a function of the line that changes by
a whole number over a period.  If it is transverse to the whole heights, a change of parameter of
degree one makes it affine, with a fixed slope up to the sign, near all of them: near a whole
height the new parameter is measured by the height itself.

## Main results

* `FurtherTheory.TangleClosure.exists_seam_parameter`: the change of parameter.
* `FurtherTheory.TangleClosure.eq_affine_of_abs_deriv`: a function whose slope is fixed up to the
  sign between two levels is affine there.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

/-- **A function whose slope is `a` or `-a` between two levels is affine as long as the affine
function stays between them.** -/
theorem eq_affine_of_abs_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a lo hi : ℝ} (ha : 0 < a)
    (habs : ∀ t, f t ∈ Ioo lo hi → |deriv f t| = a) {t x : ℝ} (ht : f t ∈ Ioo lo hi)
    (hx : f t + x * deriv f t ∈ Ioo lo hi) :
    f (t + x) = f t + x * deriv f t ∧ deriv f (t + x) = deriv f t := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  set d := deriv f t with hdt
  set S : Set ℝ := {y | f (t + y) = f t + y * d ∧ deriv f (t + y) = d} with hS
  set X : Set ℝ := (fun y => f t + y * d) ⁻¹' Ioo lo hi with hX
  have hXc : IsPreconnected X := by
    have : X = (AffineMap.lineMap (f t) (f t + d) : ℝ →ᵃ[ℝ] ℝ) ⁻¹' Ioo lo hi := by
      ext y
      simp [hX, AffineMap.lineMap_apply, add_comm]
    rw [this]
    exact ((convex_Ioo lo hi).affine_preimage _).isPreconnected
  have hScl : IsClosed S := (isClosed_eq (hf.continuous.comp (continuous_const.add continuous_id))
    (by fun_prop)).inter (isClosed_eq (hc.comp (continuous_const.add continuous_id))
      continuous_const)
  have key : ∀ y ∈ S, y ∈ X → y ∈ interior S := by
    intro y hy hyX
    have hev : ∀ᶠ w in 𝓝 y, f (t + w) ∈ Ioo lo hi ∧ |deriv f (t + w) - d| < a := by
      have h1 : Continuous fun w => f (t + w) :=
        hf.continuous.comp (continuous_const.add continuous_id)
      have h2 : Continuous fun w => |deriv f (t + w) - d| :=
        ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).abs
      have h3 : f (t + y) ∈ Ioo lo hi := hy.1 ▸ hyX
      have h4 : |deriv f (t + y) - d| < a := by rwa [hy.2, sub_self, abs_zero]
      exact (h1.continuousAt.eventually (isOpen_Ioo.mem_nhds h3)).and
        (h2.continuousAt.eventually (gt_mem_nhds h4))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hder : ∀ w ∈ Metric.ball y r, deriv f (t + w) = d := fun w hw => by
      obtain ⟨h1, h2⟩ := hball w hw
      have h3 := habs _ h1
      have h4 := habs t ht
      rw [← hdt] at h4
      rcases abs_eq_abs.1 (h3.trans h4.symm) with h | h
      · exact h
      · rw [h, ← neg_add', abs_neg, ← two_mul, abs_mul, h4, abs_two] at h2
        linarith
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds y hr)
      fun w hw => ⟨?_, hder w hw⟩)
    have hg : ∀ z ∈ Metric.ball y r, HasDerivWithinAt (fun z => f (t + z) - z * d) 0
        (Metric.ball y r) z := fun z hz => by
      have h1 : HasDerivAt (fun z => f (t + z)) (deriv f (t + z)) z :=
        HasDerivAt.comp_const_add t z (hd _).hasDerivAt
      have h2 := h1.sub ((hasDerivAt_id z).mul_const d)
      rw [hder z hz, one_mul, sub_self] at h2
      exact h2.hasDerivWithinAt
    have hconst := (convex_ball y r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hg z hz).differentiableWithinAt) (fun z hz => by
        have := (hg z hz).hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hz)
        simpa using this) hw (Metric.mem_ball_self hr)
    simp only [hy.1] at hconst
    linarith
  have h0 : (0 : ℝ) ∈ S := by simp [hS, hdt]
  have h0X : (0 : ℝ) ∈ X := by simpa [hX] using ht
  have hsub := hXc.subset_of_closure_inter_subset isOpen_interior ⟨0, h0X, key 0 h0 h0X⟩
    fun y hy => key y (closure_minimal interior_subset hScl hy.1) hy.2
  exact (interior_subset (s := S)) (hsub hx)

/-- **The change of parameter.**  A height function that changes by a whole number over a period
and is transverse to the whole heights becomes affine near all of them. -/
theorem exists_seam_parameter {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {k₀ : ℤ}
    (hper : ∀ t, h (t + 2 * Real.pi) = h t + k₀)
    (htr : ∀ t (k : ℤ), h t = k → deriv h t ≠ 0) :
    ∃ δ > 0, ∃ a > 0, ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧
      (∀ t, σ (t + 2 * Real.pi) = σ t + 2 * Real.pi) ∧
      ∀ t (k : ℤ), |h (σ t) - k| < δ → |deriv (fun s => h (σ s)) t| = a := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hds : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
  have hdper : Function.Periodic (deriv h) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun x => h (x + 2 * Real.pi)) = fun x => h x + k₀ from
      funext hper, deriv_add_const]
  set D : ℝ → ℝ := fun t => Real.sin (Real.pi * h t) ^ 2 with hD
  have hDs : ContDiff ℝ ∞ D := (Real.contDiff_sin.comp (contDiff_const.mul hh)).pow 2
  have hDper : Function.Periodic D (2 * Real.pi) := fun t => by
    simp only [hD, hper, mul_add]
    rw [mul_comm Real.pi (k₀ : ℝ), Real.sin_add_int_mul_pi, mul_pow]
    rcases Int.even_or_odd k₀ with h | h <;> simp [h.neg_one_zpow]
  -- away from a zone around the whole heights, or the slope does not vanish
  obtain ⟨b, hb, hbne⟩ : ∃ b > 0, ∀ t, D t ≤ 2 * b → deriv h t ≠ 0 := by
    have hcont : Continuous fun t => D t + deriv h t ^ 2 :=
      hDs.continuous.add (hds.continuous.pow 2)
    obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
      (nonempty_Icc.2 Real.two_pi_pos.le) hcont.continuousOn
    have hpos : 0 < D t₀ + deriv h t₀ ^ 2 := by
      rcases (sq_nonneg (Real.sin (Real.pi * h t₀))).eq_or_lt with h0 | h0
      · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h0.symm)
        have hk' : h t₀ = k := by
          have := mul_right_cancel₀ Real.pi_ne_zero ((mul_comm (h t₀) Real.pi).trans hk.symm)
          exact this
        have := htr t₀ k hk'
        positivity
      · have : 0 ≤ deriv h t₀ ^ 2 := sq_nonneg _
        simp only [hD]
        linarith
    refine ⟨(D t₀ + deriv h t₀ ^ 2) / 4, by positivity, fun t ht h0 => ?_⟩
    have hp : Function.Periodic (fun t => D t + deriv h t ^ 2) (2 * Real.pi) := fun t => by
      simp only [hDper t, hdper t]
    obtain ⟨s, hs, hse⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    have := hmin (Ico_subset_Icc_self hs)
    simp only [mem_ofPred_eq] at this
    simp only [h0] at hse
    linarith
  set χ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((D t - b) / b) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((hDs.sub contDiff_const).div_const b))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => sub_le_self _ (Real.smoothTransition.nonneg _)
  have hχzero : ∀ t, 2 * b ≤ D t → χ t = 0 := fun t ht => by
    rw [hχ]
    simp only
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_div_iff₀ hb]
    linarith
  have hχone : ∀ t, D t ≤ b → χ t = 1 := fun t ht => by
    rw [hχ]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  -- the density of the new parameter
  set r : ℝ → ℝ := fun t => (1 - χ t) + χ t * |deriv h t| with hr
  have hrs : ContDiff ℝ ∞ r := contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt (D t) (2 * b) with ht | ht
    · exact (contDiffAt_const.sub hχs.contDiffAt).add
        (hχs.contDiffAt.mul ((contDiffAt_abs (hbne t ht)).comp t hds.contDiffAt))
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hDs.continuous.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      simp [hr, hχzero s (le_of_lt hs)]
  have hrpos : ∀ t, 0 < r t := fun t => by
    rcases le_or_gt (D t) (2 * b) with ht | ht
    · have h1 := abs_pos.2 (hbne t ht)
      rcases (hχ1 t).lt_or_eq with h2 | h2
      · have := mul_nonneg (hχ0 t) h1.le
        simp only [hr]
        linarith
      · simp only [hr, h2]
        linarith
    · simp [hr, hχzero t ht.le]
  have hrper : Function.Periodic r (2 * Real.pi) := fun t => by
    simp only [hr, hχ, hDper t, hdper t]
  set R := ∫ s in (0 : ℝ)..2 * Real.pi, r s with hR
  have hRpos : 0 < R := intervalIntegral.intervalIntegral_pos_of_pos
    (hrs.continuous.intervalIntegrable _ _) hrpos Real.two_pi_pos
  set φ : ℝ → ℝ := fun t => 2 * Real.pi / R * ∫ s in (0 : ℝ)..t, r s with hφ
  have hφd : ∀ t, HasDerivAt φ (2 * Real.pi / R * r t) t := fun t =>
    (hrs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _
  have hφs : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hφd t).differentiableAt, by
      rw [show deriv φ = fun t => 2 * Real.pi / R * r t from funext fun t => (hφd t).deriv]
      exact contDiff_const.mul hrs⟩
  have hφpos : ∀ t, 0 < deriv φ t := fun t => by
    rw [(hφd t).deriv]
    exact mul_pos (div_pos Real.two_pi_pos hRpos) (hrpos t)
  have hφper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi := fun t => by
    have hi : ∀ a b, IntervalIntegrable r MeasureTheory.volume a b := fun a b =>
      hrs.continuous.intervalIntegrable a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t + 2 * Real.pi))
    have h2 := hrper.intervalIntegral_add_eq t 0
    rw [zero_add] at h2
    simp only [hφ]
    rw [← h1, h2, mul_add, ← hR, div_mul_cancel₀ _ hRpos.ne']
  obtain ⟨σ, hσ, hσpos, hσper, hφσ, -⟩ := Knot.exists_inverse_reparam hφs hφpos hφper
  refine ⟨Real.sqrt b / Real.pi, div_pos (Real.sqrt_pos.2 hb) Real.pi_pos, R / (2 * Real.pi),
    div_pos hRpos Real.two_pi_pos, σ, hσ, hσpos, hσper, fun t k ht => ?_⟩
  have hDle : D (σ t) ≤ b := by
    have h1 : Real.sin (Real.pi * h (σ t)) ^ 2 = Real.sin (Real.pi * (h (σ t) - k)) ^ 2 := by
      rw [mul_sub, mul_comm Real.pi (k : ℝ), Real.sin_sub_int_mul_pi, mul_pow]
      rcases Int.even_or_odd k with h | h <;> simp [h.neg_one_zpow]
    have h2 : |Real.sin (Real.pi * (h (σ t) - k))| ≤ Real.pi * |h (σ t) - k| := by
      refine Real.abs_sin_le_abs.trans_eq ?_
      rw [abs_mul, abs_of_pos Real.pi_pos]
    have h3 : Real.pi * |h (σ t) - k| ≤ Real.sqrt b := by
      rw [lt_div_iff₀ Real.pi_pos, mul_comm] at ht
      exact ht.le
    simp only [hD]
    rw [h1, ← sq_abs, ← Real.sq_sqrt hb.le]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h3) 2
  have hchain : deriv (fun s => h (σ s)) t = deriv h (σ t) * deriv σ t :=
    ((hd (σ t)).hasDerivAt.comp t (hσ.differentiable (by simp) t).hasDerivAt).deriv
  have hone : 2 * Real.pi / R * r (σ t) * deriv σ t = 1 := by
    have h1 := (hφd (σ t)).comp t (hσ.differentiable (by simp) t).hasDerivAt
    rw [show φ ∘ σ = id from funext hφσ] at h1
    exact h1.unique (hasDerivAt_id t)
  have hrσ : r (σ t) = |deriv h (σ t)| := by simp [hr, hχone _ hDle]
  rw [hchain, abs_mul, ← hrσ, abs_of_pos (hσpos t)]
  field_simp at hone ⊢
  linarith

end TangleClosure

end FurtherTheory

end
