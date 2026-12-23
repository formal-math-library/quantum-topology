import Canon.Lemmas.KZAssociator.Solutions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.PSeries

/-!
# Low degree terms of the Knizhnik–Zamolodchikov associator

The associator `Φ(a, b)` of `Canon.Lemmas.KZAssociator.Solutions` has constant term `1`, no term
of degree one, and the term `-ζ(2) (a b - b a)` in degree two, where `ζ(2) = π ^ 2 / 6`. The
value comes from the reflection formula `Li₂(z) + Li₂(1 - z) + log z log (1 - z) = ζ(2)` of the
dilogarithm, which is proved first.
-/

namespace KZAssociator

open Finset Filter Topology

section Dilogarithm

/-- The dilogarithm `Li₂(z) = ∑ z ^ n / n ^ 2` on the closed unit disc. -/
noncomputable def li2 (z : ℂ) : ℂ :=
  ∑' i : ℕ, ((i : ℂ) ^ 2)⁻¹ * z ^ i

theorem norm_inv_sq_le (i : ℕ) : ‖((i : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
  rcases i with _ | i
  · simp
  · rw [norm_inv, norm_pow, Complex.norm_natCast]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)

theorem sConv_inv_sq : SConv fun i : ℕ => ((i : ℂ) ^ 2)⁻¹ :=
  SConv.of_bounded norm_inv_sq_le

theorem li2_zero : li2 0 = 0 := by
  rw [li2, tsum_eq_single 0 fun i hi => by rw [zero_pow hi, mul_zero]]
  simp

/-- The derivative of the dilogarithm inside the punctured unit disc. -/
theorem hasDerivAt_li2 {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt li2 (-Complex.log (1 - z) / z) z := by
  have h := sConv_inv_sq.hasDerivAt hz
  refine h.congr_deriv ?_
  have h1 := (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq
  rw [eq_div_iff hz0, ← h1, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  have hi : ((i : ℂ) + 1) ≠ 0 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
  push_cast
  field_simp
  ring

/-- The dilogarithm is continuous on the closed unit disc. -/
theorem continuousOn_li2 : ContinuousOn li2 (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (u := fun i : ℕ => ((i : ℝ) ^ 2)⁻¹)
    (fun i => ((continuous_const.mul (continuous_pow i)).continuousOn))
    (Real.summable_nat_pow_inv.2 one_lt_two) fun i z hz => ?_
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow]
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (pow_le_one₀ (norm_nonneg z) hz1)

/-- `Li₂(1) = π ^ 2 / 6`. -/
theorem li2_one : li2 1 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  have h := Complex.hasSum_ofReal.2 hasSum_zeta_two
  rw [li2, ← h.tsum_eq]
  refine tsum_congr fun i => ?_
  push_cast
  rw [one_pow, mul_one, one_div]

/-- The reflection formula of the dilogarithm on the domain between `0` and `1`. -/
theorem li2_add_li2_one_sub {z : ℂ} (hz : z ∈ lens) :
    li2 z + li2 (1 - z) + Complex.log z * Complex.log (1 - z) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  set f : ℂ → ℂ := fun z => li2 z + li2 (1 - z) + Complex.log z * Complex.log (1 - z) with hf
  have hderiv : ∀ w ∈ lens, HasDerivAt f 0 w := by
    intro w hw
    have hw' := one_sub_mem_lens hw
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hw)
    have hw1 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hw')
    have hsub : HasDerivAt (fun y : ℂ => 1 - y) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub 1
    have h1 := hasDerivAt_li2 hw0 hw.1
    have h2 := (hasDerivAt_li2 hw1 hw'.1).comp w hsub
    have h3 := Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hw)
    have h4 := (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hw')).comp w hsub
    have h5 := (h1.add h2).add (h3.mul h4)
    refine h5.congr_deriv ?_
    simp only [Function.comp_apply, sub_sub_cancel]
    field_simp
    ring
  have hconst : ∀ w ∈ lens, f w = f 2⁻¹ := fun w hw =>
    isOpen_lens.is_const_of_deriv_eq_zero convex_lens.isPreconnected
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hderiv y hy).deriv) hw half_mem_lens
  have hlim : Tendsto (fun t : ℝ => f (t : ℂ)) (𝓝[>] 0) (𝓝 ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 2⁻¹ :=
      Ioo_mem_nhdsGT (by norm_num)
    have hcoe : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[Metric.closedBall 0 1] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · refine hmem.mono fun t ht => ?_
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        linarith [ht.2]
    have hcoe1 : Tendsto (fun t : ℝ => (1 - t : ℂ)) (𝓝[>] 0) (𝓝[Metric.closedBall 0 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Continuous fun t : ℝ => (1 - t : ℂ) :=
          continuous_const.sub Complex.continuous_ofReal
        have := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · refine hmem.mono fun t ht => ?_
        have : (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [mem_closedBall_zero_iff, this, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
    have hA : Tendsto (fun t : ℝ => li2 (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousOn_li2 0 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp hcoe
      rwa [li2_zero] at this
    have hB : Tendsto (fun t : ℝ => li2 (1 - t : ℂ)) (𝓝[>] 0)
        (𝓝 ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
      have := (continuousOn_li2 1 (by
        rw [mem_closedBall_zero_iff, norm_one])).tendsto.comp hcoe1
      rwa [li2_one] at this
    have hC : Tendsto (fun t : ℝ => Complex.log (t : ℂ) * Complex.log (1 - t : ℂ)) (𝓝[>] 0)
        (𝓝 0) := by
      have hreal : Tendsto (fun t : ℝ => Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
          have := (Real.continuous_mul_log.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using this
        have h2 : Tendsto (fun t : ℝ => 2 * |t * Real.log t|) (𝓝[>] 0) (𝓝 0) := by
          have := (h1.abs).const_mul 2
          simpa using this
        refine squeeze_zero_norm' ?_ h2
        refine hmem.mono fun t ht => ?_
        have ht0 : 0 < t := ht.1
        have ht1 : 0 < 1 - t := by linarith [ht.2]
        have hl1 : Real.log (1 - t) ≤ 0 := Real.log_nonpos ht1.le (by linarith)
        have hl2 : 1 - (1 - t)⁻¹ ≤ Real.log (1 - t) := Real.one_sub_inv_le_log_of_pos ht1
        have hl3 : -(2 * t) ≤ 1 - (1 - t)⁻¹ := by
          have : (1 - t)⁻¹ ≤ 1 + 2 * t := by
            rw [inv_le_iff_one_le_mul₀ ht1]
            nlinarith [ht.2]
          linarith
        have hl4 : |Real.log (1 - t)| ≤ 2 * t := by
          rw [abs_le]
          constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht0]
        calc |Real.log t| * |Real.log (1 - t)| ≤ |Real.log t| * (2 * t) :=
              mul_le_mul_of_nonneg_left hl4 (abs_nonneg _)
          _ = 2 * (t * |Real.log t|) := by ring
      have hcast : Tendsto (fun t : ℝ => ((Real.log t * Real.log (1 - t) : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp hreal
        rw [Complex.ofReal_zero] at this
        exact this
      refine hcast.congr' (hmem.mono fun t ht => ?_)
      show ((Real.log t * Real.log (1 - t) : ℝ) : ℂ) =
        Complex.log (t : ℂ) * Complex.log (1 - (t : ℂ))
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have : (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_log ht.1.le, ← Complex.ofReal_log ht1]
      push_cast
      ring
    have hsum := (hA.add hB).add hC
    simpa [hf] using hsum
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f (t : ℂ) = f 2⁻¹ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    exact hmem.mono fun t ht => hconst _ (ofReal_mem_lens ht.1 ht.2)
  have h2 : f 2⁻¹ = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)) hlim
  rw [← h2]
  exact hconst z hz

end Dilogarithm

section LowDegree

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A function on the domain `lens` with vanishing weak derivative and weak limit `0` at the
boundary point `0` vanishes. -/
theorem eq_zero_of_wHasDerivAt_zero_of_wTendsto {D : ℂ → M}
    (h : ∀ z ∈ lens, WHasDerivAt D 0 z) (hlim : WTendsto D (𝓝[lens] 0) 0) :
    ∀ z ∈ lens, D z = 0 := by
  have := nhdsWithin_lens_zero_neBot
  have hconst : ∀ z ∈ lens, D z = D 2⁻¹ := fun z hz =>
    eq_of_wHasDerivAt_zero isOpen_lens convex_lens.isPreconnected h hz half_mem_lens
  have h2 : D 2⁻¹ = 0 :=
    ((WTendsto.const (D 2⁻¹) (𝓝[lens] 0)).congr'
      (eventually_nhdsWithin_of_forall fun z hz => hconst z hz)).unique hlim
  intro z hz
  rw [hconst z hz, h2]

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

theorem hasDerivAt_log_one_sub {z : ℂ} (hz : z ∈ lens) :
    HasDerivAt (fun y : ℂ => Complex.log (1 - y)) (z - 1)⁻¹ z := by
  have hsub : HasDerivAt (fun y : ℂ => 1 - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have h := (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens (one_sub_mem_lens hz))).comp z hsub
  refine h.congr_deriv ?_
  rw [mul_neg_one, ← inv_neg, neg_sub]

theorem tendsto_log_one_sub_zero :
    Tendsto (fun y : ℂ => Complex.log (1 - y)) (𝓝[lens] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun y : ℂ => Complex.log (1 - y)) 0 := by
    have h2 : ContinuousAt (fun y : ℂ => 1 - y) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    refine ContinuousAt.comp (g := Complex.log) ?_ h2
    rw [sub_zero]
    exact continuousAt_clog Complex.one_mem_slitPlane
  have h3 := h1.tendsto
  simp only [sub_zero, Complex.log_one] at h3
  exact h3.mono_left nhdsWithin_le_nhds

/-- The degree one term of the series `P` of the reduced Knizhnik–Zamolodchikov equation. -/
theorem component_one_solP_kz (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 1 (solP a (fun _ => -b) z) = Complex.log (1 - z) • (b : A) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_wHasDerivAt_zero_of_wTendsto
    (D := fun z => GradedCompletion.component 𝒜 1 (solP a (fun _ => -b) z) -
      Complex.log (1 - z) • (b : A)) (fun w hw => ?_) ?_ z hz
  · have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hw)
    have h1 := dHasDerivAt_solP a (wConv_const_neg b) hw0 hw.1 1
    have h2 := WHasDerivAt.smul_const (hasDerivAt_log_one_sub hw) (b : A)
    have h3 := h1.sub h2
    have e : GradedCompletion.component 𝒜 1
        (w⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a (fun _ => -b) w -
          solP a (fun _ => -b) w * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res (fun _ => -b) w) * solP a (fun _ => -b) w) -
        (w - 1)⁻¹ • (b : A) = 0 := by
      rw [map_add, map_smul, map_sub, component_ofHomogeneous_one_mul,
        component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul, component_zero_solP,
        res_const_neg b hw.1, Submodule.coe_smul]
      simp only [mul_one, one_mul, sub_self, smul_zero, zero_add]
    rw [e] at h3
    exact h3
  · have h1 := (dTendsto_solP_zero a (wConv_const_neg b) 1).mono_left
      (nhdsWithin_le_nhds (s := lens))
    rw [GradedCompletion.component_one, if_neg one_ne_zero] at h1
    have h2 := WTendsto.smul_const tendsto_log_one_sub_zero (b : A)
    have h3 := h1.sub h2
    rw [zero_smul, sub_zero] at h3
    exact h3

end LowDegree

section LowDegree2

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

theorem tendsto_li2_zero : Tendsto li2 (𝓝[lens] 0) (𝓝 0) := by
  have h : ContinuousAt li2 0 := (sConv_inv_sq.hasDerivAt (z := 0) (by simp)).continuousAt
  have h1 := h.tendsto
  rw [li2_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- The degree two term of the series `P` of the reduced Knizhnik–Zamolodchikov equation. -/
theorem component_two_solP_kz (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 2 (solP a (fun _ => -b) z) =
      -li2 z • ((a : A) * b - b * a) + (Complex.log (1 - z) ^ 2 / 2) • ((b : A) * b) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_wHasDerivAt_zero_of_wTendsto
    (D := fun z => GradedCompletion.component 𝒜 2 (solP a (fun _ => -b) z) -
      (-li2 z • ((a : A) * b - b * a) + (Complex.log (1 - z) ^ 2 / 2) • ((b : A) * b)))
    (fun w hw => ?_) ?_ z hz
  · have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_mem_lens hw)
    have h1 := dHasDerivAt_solP a (wConv_const_neg b) hw0 hw.1 2
    have h2 := WHasDerivAt.smul_const (hasDerivAt_li2 hw0 hw.1).neg ((a : A) * b - b * a)
    have h3 := WHasDerivAt.smul_const (((hasDerivAt_log_one_sub hw).pow 2).div_const 2)
      ((b : A) * b)
    have h4 := h1.sub (h2.add h3)
    have e : GradedCompletion.component 𝒜 2
        (w⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a (fun _ => -b) w -
          solP a (fun _ => -b) w * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res (fun _ => -b) w) * solP a (fun _ => -b) w) -
        ((-(-Complex.log (1 - w) / w)) • ((a : A) * b - b * a) +
          (((2 : ℕ) : ℂ) * Complex.log (1 - w) ^ (2 - 1) * (w - 1)⁻¹ / 2) • ((b : A) * b)) = 0 := by
      rw [map_add, map_smul, map_sub, component_ofHomogeneous_one_mul,
        component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul,
        component_one_solP_kz a b hw, res_const_neg b hw.1, Submodule.coe_smul]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← smul_sub]
      rw [sub_eq_zero]
      congr 1
      · congr 1
        field_simp
      · congr 1
        push_cast
        field_simp
    rw [e] at h4
    exact h4
  · have h1 := (dTendsto_solP_zero a (wConv_const_neg b) 2).mono_left
      (nhdsWithin_le_nhds (s := lens))
    rw [GradedCompletion.component_one, if_neg (by norm_num)] at h1
    have h2 := WTendsto.smul_const tendsto_li2_zero.neg ((a : A) * b - b * a)
    have h3 := WTendsto.smul_const ((tendsto_log_one_sub_zero.pow 2).div_const 2) ((b : A) * b)
    have h4 := h1.sub (h2.add h3)
    simp only [neg_zero, zero_smul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h4
    exact h4

end LowDegree2

section LowDegree3

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The degree one term of a product of two series with constant term `1`. -/
theorem component_one_mul_of_one {S T : GradedCompletion 𝒜}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (hT : GradedCompletion.component 𝒜 0 T = 1) :
    GradedCompletion.component 𝒜 1 (S * T) =
      GradedCompletion.component 𝒜 1 S + GradedCompletion.component 𝒜 1 T := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hS, hT, one_mul, mul_one]
  rw [add_comm]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The degree two term of a product of two series with constant term `1`. -/
theorem component_two_mul_of_one {S T : GradedCompletion 𝒜}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (hT : GradedCompletion.component 𝒜 0 T = 1) :
    GradedCompletion.component 𝒜 2 (S * T) =
      GradedCompletion.component 𝒜 2 S +
        GradedCompletion.component 𝒜 1 S * GradedCompletion.component 𝒜 1 T +
        GradedCompletion.component 𝒜 2 T := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hS, hT, one_mul, mul_one]
  abel

/-- The degree one term of the solution normalised at `0`. -/
theorem component_one_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 1 (kzG0 a b z) =
      Complex.log (1 - z) • (b : A) + Complex.log z • (a : A) := by
  rw [kzG0, solG, component_one_mul_of_one (component_zero_solP _ _ _)
    (component_zero_expS _ _), component_one_solP_kz a b hz, component_one_expS]

/-- The degree two term of the solution normalised at `0`. -/
theorem component_two_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    GradedCompletion.component 𝒜 2 (kzG0 a b z) =
      -li2 z • ((a : A) * b - b * a) + (Complex.log (1 - z) ^ 2 / 2) • ((b : A) * b) +
        (Complex.log (1 - z) * Complex.log z) • ((b : A) * a) +
        (Complex.log z ^ 2 / 2) • ((a : A) * a) := by
  rw [kzG0, solG, component_two_mul_of_one (component_zero_solP _ _ _)
    (component_zero_expS _ _), component_two_solP_kz a b hz, component_one_solP_kz a b hz,
    component_one_expS, component_expS, smul_mul_smul_comm, pow_two (a : A)]
  have h2 : ((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * Complex.log z ^ 2 = Complex.log z ^ 2 / 2 := by
    rw [Nat.factorial_two, div_eq_inv_mul]
    norm_num
  rw [h2]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The associator has constant term `1`. -/
theorem component_zero_kzPhi (a b : 𝒜 1) :
    GradedCompletion.component 𝒜 0 (kzPhi a b) = 1 := by
  rw [kzPhi, GradedCompletion.component_zero_mul,
    component_zero_inverse (component_zero_kzG1 a b _), component_zero_kzG0, mul_one]

/-- The associator has no term of degree one. -/
theorem component_one_kzPhi (a b : 𝒜 1) :
    GradedCompletion.component 𝒜 1 (kzPhi a b) = 0 := by
  have h := congr(GradedCompletion.component 𝒜 1 $(kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens))
  rw [component_one_mul_of_one (component_zero_kzG1 a b _) (component_zero_kzPhi a b),
    component_one_kzG0 a b half_mem_lens, kzG1,
    component_one_kzG0 b a (one_sub_mem_lens half_mem_lens), sub_sub_cancel] at h
  have h2 : Complex.log (1 - 2⁻¹) • (b : A) + Complex.log 2⁻¹ • (a : A) =
      Complex.log 2⁻¹ • (a : A) + Complex.log (1 - 2⁻¹) • (b : A) := add_comm _ _
  rw [h2] at h
  exact (add_eq_left.1 h.symm)

/-- The degree two term of the associator is `-ζ(2) (a b - b a)`, with `ζ(2) = π ^ 2 / 6`. -/
theorem component_two_kzPhi (a b : 𝒜 1) :
    GradedCompletion.component 𝒜 2 (kzPhi a b) =
      -((Real.pi ^ 2 / 6 : ℝ) : ℂ) • ((a : A) * b - b * a) := by
  have h := congr(GradedCompletion.component 𝒜 2 $(kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens))
  rw [component_two_mul_of_one (component_zero_kzG1 a b _) (component_zero_kzPhi a b),
    component_one_kzPhi, mul_zero, add_zero, component_two_kzG0 a b half_mem_lens, kzG1,
    component_two_kzG0 b a (one_sub_mem_lens half_mem_lens), sub_sub_cancel] at h
  have hr := li2_add_li2_one_sub half_mem_lens
  rw [← hr]
  have h3 := eq_sub_of_add_eq' h.symm
  rw [h3]
  simp only [neg_smul, add_smul, smul_sub, mul_comm (Complex.log 2⁻¹)]
  abel

end LowDegree3

section Inverse

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The degree two term of a left inverse of the associator is `ζ(2) (a b - b a)`. -/
theorem component_two_of_mul_kzPhi (a b : 𝒜 1) {Ψ : GradedCompletion 𝒜}
    (h : Ψ * kzPhi a b = 1) :
    GradedCompletion.component 𝒜 2 Ψ = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) • ((a : A) * b - b * a) := by
  have h0 : GradedCompletion.component 𝒜 0 Ψ = 1 := by
    have := congr(GradedCompletion.component 𝒜 0 $h)
    rwa [GradedCompletion.component_zero_mul, component_zero_kzPhi, mul_one,
      GradedCompletion.component_zero_one] at this
  have h2 := congr(GradedCompletion.component 𝒜 2 $h)
  rw [component_two_mul_of_one h0 (component_zero_kzPhi a b), component_one_kzPhi, mul_zero,
    add_zero, component_two_kzPhi, GradedCompletion.component_one, if_neg (by norm_num),
    neg_smul] at h2
  exact sub_eq_zero.1 (by rw [← h2]; abel)

end Inverse

section Words

/-- Two different letters of the free algebra do not commute. -/
theorem ι_mul_ι_sub_ne_zero {X : Type*} {x y : X} (h : x ≠ y) :
    FreeAlgebra.ι ℂ x * FreeAlgebra.ι ℂ y - FreeAlgebra.ι ℂ y * FreeAlgebra.ι ℂ x ≠ 0 := by
  intro h0
  have hx : ∀ u : X, FreeAlgebra.ι ℂ u = FreeAlgebra.basisFreeMonoid ℂ X (FreeMonoid.of u) :=
    fun u => by rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
  rw [sub_eq_zero, hx x, hx y, FreeAlgebra.basisFreeMonoid_mul,
    FreeAlgebra.basisFreeMonoid_mul] at h0
  have h1 := (FreeAlgebra.basisFreeMonoid ℂ X).injective h0
  have h2 := congrArg FreeMonoid.toList h1
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at h2
  exact h h2.1

end Words

end KZAssociator
