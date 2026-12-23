/-
The estimate of first order for the equation on the cylinder.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The estimate of first order

Let `y = T x` for a symmetric operator `T` and a path `x` with compact support in a Hilbert space.
Then `x'` and `y` are orthogonal in square mean, so both are bounded by `x' - y`.  With a weight,
and with a bounded term `B`, they are bounded by `x' + B x - y` and `x`.

## Main definition

* `FarTopology.InstantonClosed.Cylinder.mass φ p`: the square integral of a path with the weight
  `exp φ`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.integral_norm_sub_sq`: the two parts are orthogonal.
* `FarTopology.InstantonClosed.Cylinder.integral_exp_norm_sq_add_le`: **the estimate.**
* `FarTopology.InstantonClosed.Cylinder.surjective_of_forall_exists_near`: operators which are onto
  up to a small error.
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

section Mass

variable {E : Type*} [NormedAddCommGroup E] {φ c : ℝ → ℝ} {p q : ℝ → E} {δ : ℝ}

/-- The square integral of a path with the weight `exp φ`. -/
def mass (φ : ℝ → ℝ) (p : ℝ → E) : ℝ := ∫ t, exp (φ t) ^ 2 * ‖p t‖ ^ 2

/-- The square integral is not negative. -/
theorem mass_nonneg (φ : ℝ → ℝ) (p : ℝ → E) : 0 ≤ mass φ p := integral_nonneg fun _ => by positivity

/-- The square integral of a sum. -/
theorem mass_add_le (hp : Integrable fun t => exp (φ t) ^ 2 * ‖p t‖ ^ 2)
    (hq : Integrable fun t => exp (φ t) ^ 2 * ‖q t‖ ^ 2) :
    mass φ (fun t => p t + q t) ≤ 2 * (mass φ p + mass φ q) := by
  rw [mass, mass, mass, ← integral_add hp hq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => by positivity) ((hp.fun_add hq).const_mul 2)
    (.of_forall fun t => ?_)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (p t) (q t)) 2
  show exp (φ t) ^ 2 * ‖p t + q t‖ ^ 2 ≤ 2 * (exp (φ t) ^ 2 * ‖p t‖ ^ 2 + exp (φ t) ^ 2 * ‖q t‖ ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (exp (φ t))),
    mul_nonneg (sq_nonneg (exp (φ t))) (sq_nonneg (‖p t‖ - ‖q t‖))]

/-- Comparison of square integrals with near weights. -/
theorem mass_le_mul_integral {ψ g : ℝ → ℝ} {c K : ℝ} (hφ : ∀ t, φ t ≤ ψ t + c)
    (hg : Integrable fun t => exp (ψ t) ^ 2 * g t) (h : ∀ t, ‖p t‖ ^ 2 ≤ K * g t) :
    mass φ p ≤ exp c ^ 2 * K * ∫ t, exp (ψ t) ^ 2 * g t := by
  rw [mass, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => by positivity) (hg.const_mul _)
    (.of_forall fun t => ?_)
  have h1 := pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 (hφ t)) 2
  refine (mul_le_mul h1 (h t) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [exp_add]
  ring

/-- The square integral of a path times a bounded function. -/
theorem mass_smul_le [NormedSpace ℝ E] (hp : Integrable fun t => exp (φ t) ^ 2 * ‖p t‖ ^ 2)
    (hc : ∀ t, |c t| ≤ δ) : mass φ (fun t => c t • p t) ≤ δ ^ 2 * mass φ p := by
  rw [mass, mass, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => by positivity) (hp.const_mul _)
    (.of_forall fun t => ?_)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hc t) 2
  show exp (φ t) ^ 2 * ‖c t • p t‖ ^ 2 ≤ δ ^ 2 * (exp (φ t) ^ 2 * ‖p t‖ ^ 2)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Mass

section Estimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x x' y y' : ℝ → H}
  (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) (hx' : Continuous x')
  (hy' : Continuous y') (hxs : HasCompactSupport x) (hys : HasCompactSupport y)
  (h : ∀ t, ⟪x' t, y t⟫ = ⟪x t, y' t⟫)
include hx hy hx' hxs hys h

/-- The derivative of a path and its image under a symmetric operator are orthogonal in square
mean. -/
theorem integral_norm_sub_sq :
    ∫ t, ‖x' t - y t‖ ^ 2 = (∫ t, ‖x' t‖ ^ 2) + ∫ t, ‖y t‖ ^ 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hi {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ t, y t = 0 → f t = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (hys.mono fun t ht h0 => ht (hs t h0))
  have h0 : ∫ t, 2 * ⟪x' t, y t⟫ = 0 := by
    have hs : HasCompactSupport fun t => ⟪x t, y t⟫ := hxs.mono fun t ht h0 => ht (by simp [h0])
    have hl {l : Filter ℝ} (hl : l ≤ cocompact ℝ) : Tendsto (fun t => ⟪x t, y t⟫) l (𝓝 0) :=
      hs.is_zero_at_infty.mono_left hl
    simpa using integral_of_hasDerivAt_of_tendsto
      (fun t => ((hx t).inner ℝ (hy t)).congr_deriv (by rw [← h]; ring : _ = 2 * ⟪x' t, y t⟫))
      (hi (by fun_prop) fun t h0 => by simp [h0]) (hl atBot_le_cocompact) (hl atTop_le_cocompact)
  have h1 : Integrable fun t => ‖x' t‖ ^ 2 := by
    have hx's : HasCompactSupport x' := by
      rw [← funext fun t => (hx t).deriv]
      exact hxs.deriv
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hx's.mono fun t ht h0 => ht (by simp [h0]))
  have h2 : Integrable fun t => ‖y t‖ ^ 2 := hi (by fun_prop) fun t h0 => by simp [h0]
  have h3 : Integrable fun t => 2 * ⟪x' t, y t⟫ := hi (by fun_prop) fun t h0 => by simp [h0]
  simp only [norm_sub_sq_real]
  rw [integral_add (f := fun t => ‖x' t‖ ^ 2 - 2 * ⟪x' t, y t⟫) (h1.sub h3) h2,
    integral_sub h1 h3, h0, sub_zero]

/-- **The estimate** with a weight and a bounded term. -/
theorem integral_exp_norm_sq_add_le {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : Continuous d) {m b : ℝ} (hm : ∀ t, |d t| ≤ m) {z : ℝ → H} (hz : Continuous z)
    (hb : ∀ t, ‖z t‖ ≤ b * ‖x t‖) :
    ∫ t, exp (φ t) ^ 2 * (‖x t‖ ^ 2 + (‖x' t‖ ^ 2 + ‖y t‖ ^ 2)) ≤
      6 * mass φ (fun t => x' t + z t - y t) + (8 * m ^ 2 + 6 * b ^ 2 + 1) * mass φ x := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hx's : HasCompactSupport x' := by
    rw [← funext fun t => (hx t).deriv]
    exact hxs.deriv
  have hi {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ t, x t = 0 → x' t = 0 → y t = 0 → f t = 0) :
      Integrable f := by
    refine hf.integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((hxs.isCompact.union hx's.isCompact).union hys.isCompact)
        fun t ht => ?_)
    simp only [mem_union, not_or] at ht
    exact hs t (image_eq_zero_of_notMem_tsupport ht.1.1) (image_eq_zero_of_notMem_tsupport ht.1.2)
      (image_eq_zero_of_notMem_tsupport ht.2)
  have hz0 (t : ℝ) (h0 : x t = 0) : z t = 0 := norm_le_zero_iff.1 (by simpa [h0] using hb t)
  have h1 := integral_norm_sub_sq (x := fun t => exp (φ t) • x t)
    (x' := fun t => exp (φ t) • (x' t + d t • x t)) (y := fun t => exp (φ t) • y t)
    (y' := fun t => exp (φ t) • (y' t + d t • y t))
    (fun t => ((hφ t).exp.fun_smul (hx t)).congr_deriv (by module))
    (fun t => ((hφ t).exp.fun_smul (hy t)).congr_deriv (by module)) (by fun_prop)
    hxs.smul_left hys.smul_left fun t => by
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, h]
      ring
  have hI1 : Integrable fun t => ‖exp (φ t) • (x' t + d t • x t)‖ ^ 2 :=
    hi (by fun_prop) fun t h0 h1 _ => by simp [h0, h1]
  have hI2 : Integrable fun t => ‖exp (φ t) • y t‖ ^ 2 :=
    hi (by fun_prop) fun t _ _ h2 => by simp [h2]
  have hI3 : Integrable fun t => exp (φ t) ^ 2 * ‖x t‖ ^ 2 :=
    hi (by fun_prop) fun t h0 _ _ => by simp [h0]
  have hI4 : Integrable fun t => exp (φ t) ^ 2 * ‖x' t + z t - y t‖ ^ 2 :=
    hi (by fun_prop) fun t h0 h1 h2 => by simp [h1, h2, hz0 t h0]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hdx (t : ℝ) : ‖d t • x t‖ ≤ m * ‖x t‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hm t) (norm_nonneg _)
  have h2 : ∫ t, exp (φ t) ^ 2 * (‖x' t‖ ^ 2 + ‖y t‖ ^ 2) ≤
      ∫ t, (2 * (‖exp (φ t) • (x' t + d t • x t)‖ ^ 2 + ‖exp (φ t) • y t‖ ^ 2) +
        2 * m ^ 2 * (exp (φ t) ^ 2 * ‖x t‖ ^ 2)) := by
    refine integral_mono (hi (by fun_prop) fun t _ h1 h2 => by simp [h1, h2])
      (((hI1.fun_add hI2).const_mul 2).fun_add (hI3.const_mul _)) fun t => ?_
    simp only [norm_smul, mul_pow, norm_of_nonneg (exp_pos _).le]
    have h3 : ‖x' t‖ ^ 2 ≤ 2 * ‖x' t + d t • x t‖ ^ 2 + 2 * m ^ 2 * ‖x t‖ ^ 2 := by
      have h4 := norm_sub_le (x' t + d t • x t) (d t • x t)
      rw [add_sub_cancel_right] at h4
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans (add_le_add le_rfl (hdx t))) 2
      nlinarith [sq_nonneg (‖x' t + d t • x t‖ - m * ‖x t‖)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (exp (φ t))),
      mul_nonneg (sq_nonneg (exp (φ t))) (sq_nonneg ‖y t‖)]
  rw [integral_add ((hI1.fun_add hI2).const_mul 2) (hI3.const_mul _), integral_const_mul,
    integral_const_mul, integral_add hI1 hI2, ← h1] at h2
  have h3 : ∫ t, ‖exp (φ t) • (x' t + d t • x t) - exp (φ t) • y t‖ ^ 2 ≤
      ∫ t, (3 * (exp (φ t) ^ 2 * ‖x' t + z t - y t‖ ^ 2) +
        3 * (m ^ 2 + b ^ 2) * (exp (φ t) ^ 2 * ‖x t‖ ^ 2)) := by
    refine integral_mono (hi (by fun_prop) fun t h0 h1 h2 => by simp [h0, h1, h2])
      ((hI4.const_mul 3).add (hI3.const_mul _)) fun t => ?_
    have h4 : exp (φ t) • (x' t + d t • x t) - exp (φ t) • y t =
        exp (φ t) • ((x' t + z t - y t) + d t • x t - z t) := by module
    have h5 : ‖(x' t + z t - y t) + d t • x t - z t‖ ≤
        ‖x' t + z t - y t‖ + m * ‖x t‖ + b * ‖x t‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hdx t)))
        (hb t))
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 : ‖(x' t + z t - y t) + d t • x t - z t‖ ^ 2 ≤
        3 * ‖x' t + z t - y t‖ ^ 2 + 3 * (m ^ 2 + b ^ 2) * ‖x t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x' t + z t - y t‖ - m * ‖x t‖),
        sq_nonneg (‖x' t + z t - y t‖ - b * ‖x t‖), sq_nonneg (m * ‖x t‖ - b * ‖x t‖)]
    rw [h4, norm_smul, mul_pow, norm_of_nonneg (exp_pos _).le]
    nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (exp (φ t)))]
  rw [integral_add (hI4.const_mul 3) (hI3.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  simp only [mul_add]
  rw [integral_add hI3 (hi (by fun_prop) fun t _ h1 h2 => by simp [h1, h2]), mass, mass]
  simp only [← mul_add]
  linarith

end Estimate

/-- **Operators which are onto up to a small error** are onto. -/
theorem surjective_of_forall_exists_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F) {C q : ℝ}
    (hq : q < 1) (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - D x‖ ≤ q * ‖y‖) : Function.Surjective D := by
  choose g hg hg' using h
  intro y
  set r := max q 0
  have hr : r < 1 := max_lt hq one_pos
  set s : ℕ → F := fun n => (fun z => z - D (g z))^[n] y
  have hs (n : ℕ) : s (n + 1) = s n - D (g (s n)) := Function.iterate_succ_apply' ..
  have hn (n : ℕ) : ‖s n‖ ≤ r ^ n * ‖y‖ := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [hs, pow_succ', mul_assoc]
      exact (hg' _).trans (mul_le_mul (le_max_left _ _) ih (norm_nonneg _) (le_max_right _ _))
  have hgeo := summable_geometric_of_lt_one (le_max_right q 0) hr
  have hsum : Summable fun n => g (s n) := by
    refine .of_norm_bounded (g := fun n => |C| * ‖y‖ * r ^ n) (hgeo.mul_left _) fun n => ?_
    refine (hg _).trans
      ((mul_le_mul (le_abs_self C) (hn n) (norm_nonneg _) (abs_nonneg C)).trans_eq ?_)
    ring
  refine ⟨∑' n, g (s n), tendsto_nhds_unique
    ((D.continuous.tendsto _).comp hsum.hasSum.tendsto_sum_nat) ?_⟩
  have h0 : Tendsto s atTop (𝓝 0) := squeeze_zero_norm hn
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right q 0) hr).mul_const ‖y‖)
  have h1 (n : ℕ) : D (∑ k ∈ Finset.range n, g (s k)) = y - s n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hs]
      abel
  simpa [Function.comp_def, h1] using h0.const_sub y

end FarTopology.InstantonClosed.Cylinder
