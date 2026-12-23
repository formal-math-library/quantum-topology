/-
The degree three term of the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.KZAssociator.Values
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Module

/-!
# The degree three term of the Knizhnik–Zamolodchikov associator

The associator `Φ(a, b)` of `Canon.Lemmas.KZAssociator.Solutions` has the term
`-ζ(3) ([a, [a, b]] + [b, [a, b]])` in degree three.  The degree three term of the series `P` of
the solution normalised at `0` is written with the trilogarithm `Li₃` and with the primitive
`S` of `log (1 - z) ^ 2 / (2 z)`, for which the closed form
`S(z) = ζ(3) - Li₃(1 - z) + log (1 - z) Li₂(1 - z) + log (1 - z) ^ 2 log z / 2` is used; the
value of the associator then follows from the comparison of the two normalised solutions at
`z = 1 / 2` and the reflection formula of the dilogarithm.

## Main results

* `KZAssociator.li3`, `KZAssociator.hasDerivAt_li3`, `KZAssociator.li3_one`: the trilogarithm,
  its derivative `Li₂(z) / z` and its value `ζ(3)` at `1`.
* `KZAssociator.component_three_solP_kz`, `KZAssociator.component_three_kzG0`: the degree three
  terms of the series `P` and of the solution normalised at `0`.
* `KZAssociator.component_three_kzPhi`: the degree three term of the associator.
-/

namespace KZAssociator

open Finset Filter Topology

section Trilogarithm

/-- The trilogarithm `Li₃(z) = ∑ z ^ n / n ^ 3` on the closed unit disc. -/
noncomputable def li3 (z : ℂ) : ℂ :=
  ∑' i : ℕ, ((i : ℂ) ^ 3)⁻¹ * z ^ i

theorem norm_inv_cube_le (i : ℕ) : ‖((i : ℂ) ^ 3)⁻¹‖ ≤ 1 := by
  rcases i with _ | i
  · simp
  · rw [norm_inv, norm_pow, Complex.norm_natCast]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)

theorem sConv_inv_cube : SConv fun i : ℕ => ((i : ℂ) ^ 3)⁻¹ :=
  SConv.of_bounded norm_inv_cube_le

theorem li3_zero : li3 0 = 0 := by
  rw [li3, tsum_eq_single 0 fun i hi => by rw [zero_pow hi, mul_zero]]
  simp

/-- The derivative of the trilogarithm inside the punctured unit disc. -/
theorem hasDerivAt_li3 {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt li3 (li2 z / z) z := by
  have h := sConv_inv_cube.hasDerivAt hz
  refine h.congr_deriv ?_
  rw [eq_div_iff hz0, li2, (sConv_inv_sq.summable hz).tsum_eq_zero_add, ← tsum_mul_right]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
    pow_zero, mul_one, zero_add]
  refine tsum_congr fun i => ?_
  have hi : ((i : ℂ) + 1) ≠ 0 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
  push_cast
  field_simp
  ring

/-- The trilogarithm is continuous on the closed unit disc. -/
theorem continuousOn_li3 : ContinuousOn li3 (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (u := fun i : ℕ => ((i : ℝ) ^ 3)⁻¹)
    (fun i => ((continuous_const.mul (continuous_pow i)).continuousOn))
    (Real.summable_nat_pow_inv.2 (by norm_num)) fun i z hz => ?_
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow]
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  exact mul_le_of_le_one_right (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg i) 3))
    (pow_le_one₀ (norm_nonneg z) hz1)

/-- `Li₃(1) = ζ(3)`. -/
theorem li3_one : li3 1 = riemannZeta 3 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  rw [li3]
  simp only [Nat.cast_ofNat] at h
  rw [h]
  refine tsum_congr fun i => ?_
  rw [one_pow, mul_one, one_div]

end Trilogarithm

section Nielsen

/-- The primitive `S(z)` of `log (1 - z) ^ 2 / (2 z)` that vanishes at `0`, in closed form:
`S(z) = Li₃(1) - Li₃(1 - z) + log (1 - z) Li₂(1 - z) + log (1 - z) ^ 2 log z / 2`. -/
noncomputable def s12 (z : ℂ) : ℂ :=
  li3 1 - li3 (1 - z) + Complex.log (1 - z) * li2 (1 - z) +
    Complex.log (1 - z) ^ 2 * Complex.log z / 2

theorem hasDerivAt_s12 {z : ℂ} (hz : z ∈ lens) :
    HasDerivAt s12 (Complex.log (1 - z) ^ 2 / (2 * z)) z := by
  have hz' := one_sub_mem_lens hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hz)
  have hz1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hz')
  have hsub : HasDerivAt (fun y : ℂ => 1 - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have h1 := (hasDerivAt_li3 hz1 hz'.1).comp z hsub
  have h2 := (hasDerivAt_li2 hz1 hz'.1).comp z hsub
  have h3 := hasDerivAt_log_one_sub hz
  have h4 := Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hz)
  have h5 := (((hasDerivAt_const z (li3 1)).sub h1).add (h3.mul h2)).add
    (((h3.pow 2).mul h4).div_const 2)
  refine h5.congr_deriv ?_
  simp only [Function.comp_apply, sub_sub_cancel, Pi.pow_apply]
  have hz2 : z - 1 ≠ 0 := fun h => hz1 (by rw [← neg_sub, h, neg_zero])
  field_simp
  ring

theorem tendsto_sq_log_one_sub_mul_log :
    Tendsto (fun z : ℂ => Complex.log (1 - z) ^ 2 * Complex.log z) (𝓝[lens] 0) (𝓝 0) := by
  have hg : Continuous fun z : ℂ =>
      9 / 4 * (‖z‖ * |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ ^ 2) := by
    have h1 : Continuous fun z : ℂ => ‖z‖ * Real.log ‖z‖ :=
      Real.continuous_mul_log.comp continuous_norm
    exact continuous_const.mul ((continuous_norm.mul h1.abs).add
      (continuous_const.mul (continuous_norm.pow 2)))
  have h0 : Tendsto (fun z : ℂ => 9 / 4 * (‖z‖ * |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ ^ 2))
      (𝓝[lens] 0) (𝓝 0) := by
    have := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := lens))
    simpa using this
  refine squeeze_zero_norm' ?_ h0
  have hball : ∀ᶠ z : ℂ in 𝓝[lens] 0, ‖z‖ ≤ 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
        fun z hz => mem_closedBall_zero_iff.1 hz)
  filter_upwards [hball] with z hz
  have h1 : ‖Complex.log (1 - z)‖ ≤ 3 / 2 * ‖z‖ := by
    have := Complex.norm_log_one_add_half_le_self (z := -z) (by rwa [norm_neg])
    rwa [← sub_eq_add_neg, norm_neg] at this
  have h2 : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
    calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |Real.log ‖z‖| + Real.pi := by
          rw [Complex.log_re, Complex.log_im]
          exact add_le_add_right (Complex.abs_arg_le_pi z) _
  rw [norm_mul, norm_pow]
  calc ‖Complex.log (1 - z)‖ ^ 2 * ‖Complex.log z‖
      ≤ (3 / 2 * ‖z‖) ^ 2 * (|Real.log ‖z‖| + Real.pi) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (by positivity)
    _ = 9 / 4 * (‖z‖ * |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ ^ 2) := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
        ring

theorem tendsto_s12_zero : Tendsto s12 (𝓝[lens] 0) (𝓝 0) := by
  have hsub : Tendsto (fun z : ℂ => 1 - z) (𝓝[lens] 0) (𝓝[Metric.closedBall 0 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun z : ℂ => 1 - z) (𝓝 0) (𝓝 (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz =>
        mem_closedBall_zero_iff.2 (one_sub_mem_lens hz).1.le
  have h1mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_one]
  have h3 : Tendsto (fun z => li3 (1 - z)) (𝓝[lens] 0) (𝓝 (li3 1)) :=
    (continuousOn_li3 1 h1mem).tendsto.comp hsub
  have h2 : Tendsto (fun z => li2 (1 - z)) (𝓝[lens] 0) (𝓝 (li2 1)) :=
    (continuousOn_li2 1 h1mem).tendsto.comp hsub
  have h := (((tendsto_const_nhds (x := li3 1)).sub h3).add
    (tendsto_log_one_sub_zero.mul h2)).add (tendsto_sq_log_one_sub_mul_log.div_const 2)
  simp only [sub_self, zero_mul, add_zero, zero_div] at h
  exact h

end Nielsen

section DegreeThree

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

theorem tendsto_li3_zero : Tendsto li3 (𝓝[lens] 0) (𝓝 0) := by
  have h : ContinuousAt li3 0 := (sConv_inv_cube.hasDerivAt (z := 0) (by simp)).continuousAt
  have h1 := h.tendsto
  rw [li3_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- The degree three term of the series `P` of the reduced Knizhnik–Zamolodchikov equation. -/
theorem component_three_solP_kz (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 3 (solP a (fun _ => -b) z) =
      -li3 z • ((a : A) * (a * b - b * a) - (a * b - b * a) * a) +
        s12 z • ((a : A) * (b * b) - b * b * a) +
        -(li2 z * Complex.log (1 - z) + 2 * s12 z) • ((b : A) * (a * b - b * a)) +
        (Complex.log (1 - z) ^ 3 / 6) • ((b : A) * (b * b)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_wHasDerivAt_zero_of_wTendsto
    (D := fun z => GradedCompletion.component 𝒜 3 (solP a (fun _ => -b) z) -
      (-li3 z • ((a : A) * (a * b - b * a) - (a * b - b * a) * a) +
        s12 z • ((a : A) * (b * b) - b * b * a) +
        -(li2 z * Complex.log (1 - z) + 2 * s12 z) • ((b : A) * (a * b - b * a)) +
        (Complex.log (1 - z) ^ 3 / 6) • ((b : A) * (b * b))))
    (fun w hw => ?_) ?_ z hz
  · have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hw)
    have hw1 : w - 1 ≠ 0 := by
      have := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens (one_sub_mem_lens hw))
      intro h
      exact this (by rw [← neg_sub, h, neg_zero])
    have h1 := dHasDerivAt_solP a (wConv_const_neg b) hw0 hw.1 3
    have h2 := WHasDerivAt.smul_const (hasDerivAt_li3 hw0 hw.1).neg
      ((a : A) * (a * b - b * a) - (a * b - b * a) * a)
    have h3 := WHasDerivAt.smul_const (hasDerivAt_s12 hw) ((a : A) * (b * b) - b * b * a)
    have h4 := WHasDerivAt.smul_const
      (((hasDerivAt_li2 hw0 hw.1).mul (hasDerivAt_log_one_sub hw)).add
        ((hasDerivAt_s12 hw).const_mul 2)).neg ((b : A) * (a * b - b * a))
    have h5 := WHasDerivAt.smul_const (((hasDerivAt_log_one_sub hw).pow 3).div_const 6)
      ((b : A) * (b * b))
    have h6 := h1.sub (((h2.add h3).add h4).add h5)
    have e : GradedCompletion.component 𝒜 3
        (w⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a (fun _ => -b) w -
          solP a (fun _ => -b) w * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res (fun _ => -b) w) * solP a (fun _ => -b) w) -
        ((-(li2 w / w)) • ((a : A) * (a * b - b * a) - (a * b - b * a) * a) +
          (Complex.log (1 - w) ^ 2 / (2 * w)) • ((a : A) * (b * b) - b * b * a) +
          (-(-Complex.log (1 - w) / w * Complex.log (1 - w) + li2 w * (w - 1)⁻¹ +
            2 * (Complex.log (1 - w) ^ 2 / (2 * w)))) • ((b : A) * (a * b - b * a)) +
          (((3 : ℕ) : ℂ) * Complex.log (1 - w) ^ (3 - 1) * (w - 1)⁻¹ / 6) •
            ((b : A) * (b * b))) = 0 := by
      rw [map_add, map_smul, map_sub, component_ofHomogeneous_one_mul,
        component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul,
        component_two_solP_kz a b hw, res_const_neg b hw.1, Submodule.coe_smul]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      have e1 : (2 * w)⁻¹ = 2⁻¹ * w⁻¹ := by rw [mul_inv]
      simp only [div_eq_mul_inv, e1]
      push_cast
      module
    rw [e] at h6
    exact h6
  · have h1 := (dTendsto_solP_zero a (wConv_const_neg b) 3).mono_left
      (nhdsWithin_le_nhds (s := lens))
    rw [GradedCompletion.component_one, if_neg (by norm_num)] at h1
    have h2 := WTendsto.smul_const tendsto_li3_zero.neg
      ((a : A) * (a * b - b * a) - (a * b - b * a) * a)
    have h3 := WTendsto.smul_const tendsto_s12_zero ((a : A) * (b * b) - b * b * a)
    have h4 := WTendsto.smul_const
      ((tendsto_li2_zero.mul tendsto_log_one_sub_zero).add (tendsto_s12_zero.const_mul 2)).neg
      ((b : A) * (a * b - b * a))
    have h5 := WTendsto.smul_const ((tendsto_log_one_sub_zero.pow 3).div_const 6)
      ((b : A) * (b * b))
    have h6 := h1.sub (((h2.add h3).add h4).add h5)
    simp only [neg_zero, zero_smul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero] at h6
    exact h6

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The degree three term of a product of two series with constant term `1`. -/
theorem component_three_mul_of_one {S T : GradedCompletion 𝒜}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (hT : GradedCompletion.component 𝒜 0 T = 1) :
    GradedCompletion.component 𝒜 3 (S * T) =
      GradedCompletion.component 𝒜 3 S +
        GradedCompletion.component 𝒜 2 S * GradedCompletion.component 𝒜 1 T +
        GradedCompletion.component 𝒜 1 S * GradedCompletion.component 𝒜 2 T +
        GradedCompletion.component 𝒜 3 T := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hS, hT, one_mul, mul_one, Nat.reduceSub]
  abel

/-- The degree three term of the solution normalised at `0`. -/
theorem component_three_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 3 (kzG0 a b z) =
      -li3 z • ((a : A) * (a * b - b * a) - (a * b - b * a) * a) +
        s12 z • ((a : A) * (b * b) - b * b * a) +
        -(li2 z * Complex.log (1 - z) + 2 * s12 z) • ((b : A) * (a * b - b * a)) +
        (Complex.log (1 - z) ^ 3 / 6) • ((b : A) * (b * b)) +
        (-li2 z • ((a : A) * b - b * a) + (Complex.log (1 - z) ^ 2 / 2) • ((b : A) * b)) *
          Complex.log z • (a : A) +
        Complex.log (1 - z) • (b : A) * (Complex.log z ^ 2 / 2) • ((a : A) * a) +
        (Complex.log z ^ 3 / 6) • ((a : A) * (a * a)) := by
  rw [kzG0, solG, component_three_mul_of_one (component_zero_solP _ _ _)
    (component_zero_expS _ _), component_three_solP_kz a b hz, component_two_solP_kz a b hz,
    component_one_solP_kz a b hz, component_one_expS, component_expS, component_expS,
    pow_two (a : A), pow_succ (a : A) 2, pow_two (a : A), mul_assoc (a : A)]
  have h2 : ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * Complex.log z ^ 2 = Complex.log z ^ 2 / 2 := by
    rw [Nat.factorial_two, div_eq_inv_mul]
    norm_num
  have h3 : ((Nat.factorial 3 : ℕ) : ℂ)⁻¹ * Complex.log z ^ 3 = Complex.log z ^ 3 / 6 := by
    rw [show Nat.factorial 3 = 6 from rfl, div_eq_inv_mul]
    norm_num
  rw [h2, h3]

/-- The degree three term of the associator is `-ζ(3) ([a, [a, b]] + [b, [a, b]])`, with
`ζ(3) = Li₃(1)`. -/
theorem component_three_kzPhi (a b : 𝒜 1) :
    GradedCompletion.component 𝒜 3 (kzPhi a b) =
      -li3 1 • (((a : A) * (a * b - b * a) - (a * b - b * a) * a) +
        ((b : A) * (a * b - b * a) - (a * b - b * a) * b)) := by
  have h := congr(GradedCompletion.component 𝒜 3 $(kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens))
  rw [component_three_mul_of_one (component_zero_kzG1 a b _) (component_zero_kzPhi a b),
    component_one_kzPhi, mul_zero, add_zero, component_two_kzPhi,
    component_three_kzG0 a b half_mem_lens, kzG1,
    component_three_kzG0 b a (one_sub_mem_lens half_mem_lens),
    component_one_kzG0 b a (one_sub_mem_lens half_mem_lens), sub_sub_cancel] at h
  have e : (1 - 2⁻¹ : ℂ) = 2⁻¹ := by norm_num
  have hr := li2_add_li2_one_sub half_mem_lens
  have hs : s12 2⁻¹ = li3 1 - li3 2⁻¹ + Complex.log 2⁻¹ * li2 2⁻¹ +
      Complex.log 2⁻¹ ^ 2 * Complex.log 2⁻¹ / 2 := by
    rw [s12, e]
  rw [e] at h hr
  rw [hs, ← hr] at h
  have h3 := eq_sub_of_add_eq' h.symm
  rw [h3]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  module

end DegreeThree

end KZAssociator
