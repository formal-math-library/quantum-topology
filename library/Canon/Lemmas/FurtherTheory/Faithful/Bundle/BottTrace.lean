/-
The trace of the commutator of two derivatives of a Toeplitz idempotent.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.FourierLoop
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Toeplitz

/-!
# The curvature of Toeplitz idempotents

Let `q` be a polynomial with coefficients in a Banach algebra that is invertible on the circle.  The
trace of the commutator of two derivatives of its Toeplitz idempotent, on the image of the
idempotent, is the pairing of the logarithmic derivatives of `q` along the circle.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.poly`: the values of a polynomial on the circle.
* `FurtherTheory.Faithful.Wiener.sum_trace_sub`: the trace.
-/

open Finset MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful.Wiener

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The value on the circle of the polynomial of degree `M` with coefficients `q`. -/
def poly (M : ℕ) (q : ℤ → 𝔸) (θ : ℝ) : 𝔸 := ∑ s ∈ range (M + 1), char s θ • q s

omit [CompleteSpace 𝔸] in
theorem isSmoothLoop_poly (M : ℕ) (q : ℤ → 𝔸) : IsSmoothLoop (poly M q) where
  contDiff := ContDiff.sum fun s _ => (contDiff_char s).smul contDiff_const
  periodic θ := by simp only [poly, char_add_one]

omit [CompleteSpace 𝔸] in
theorem IsSmoothLoop.mul {f g : ℝ → 𝔸} (hf : IsSmoothLoop f) (hg : IsSmoothLoop g) :
    IsSmoothLoop fun θ => f θ * g θ where
  contDiff := hf.contDiff.mul hg.contDiff
  periodic θ := by simp only [hf.periodic θ, hg.periodic θ]

omit [CompleteSpace 𝔸] in
theorem IsSmoothLoop.neg {f : ℝ → 𝔸} (hf : IsSmoothLoop f) : IsSmoothLoop fun θ => -f θ where
  contDiff := hf.contDiff.neg
  periodic θ := by simp only [hf.periodic θ]

/-- The coefficients of a polynomial times a function. -/
theorem coef_poly_mul {M : ℕ} {q : ℤ → 𝔸} (hq : IsPolynomial M q) {f : ℝ → 𝔸} (hf : Continuous f) :
    coef (fun θ => poly M q θ * f θ) = conv q (coef f) := by
  funext n
  have h1 : ∀ θ, char (-n) θ • (poly M q θ * f θ) =
      ∑ s ∈ range (M + 1), q s * (char (-(n - s)) θ • f θ) := fun θ => by
    rw [poly, sum_mul, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [smul_mul_assoc, smul_smul, mul_smul_comm, ← char_add]
    congr 3
    ring
  have hc : ∀ k : ℤ, Continuous fun θ => char k θ • f θ := fun k => (continuous_char k).smul hf
  have h2 : ∀ s ∈ range (M + 1), IntervalIntegrable
      (fun θ => q s * (char (-(n - s)) θ • f θ)) volume 0 1 := fun s _ =>
    (continuous_const.mul (hc _)).intervalIntegrable _ _
  rw [coef, intervalIntegral.integral_congr fun θ _ => h1 θ,
    intervalIntegral.integral_finsetSum h2, conv,
    ← (Equiv.subLeft n).tsum_eq, tsum_eq_sum_range (M := M + 1)]
  · refine sum_congr rfl fun s _ => ?_
    rw [Equiv.subLeft_apply, sub_sub_cancel, coef]
    exact ((ContinuousLinearMap.mul ℂ 𝔸 (q s)).intervalIntegral_comp_comm
      ((hc _).intervalIntegrable _ _))
  · intro k hk
    rw [Equiv.subLeft_apply, sub_sub_cancel, hq k (by push_cast at hk; omega), zero_mul]

/-- The coefficients of a function times a polynomial. -/
theorem coef_mul_poly {M : ℕ} {q : ℤ → 𝔸} (hq : IsPolynomial M q) {f : ℝ → 𝔸} (hf : Continuous f) :
    coef (fun θ => f θ * poly M q θ) = conv (coef f) q := by
  funext n
  have h1 : ∀ θ, char (-n) θ • (f θ * poly M q θ) =
      ∑ s ∈ range (M + 1), (char (-(n - s)) θ • f θ) * q s := fun θ => by
    rw [poly, mul_sum, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_smul_comm, smul_smul, smul_mul_assoc, ← char_add]
    congr 2
    ring
  have hc : ∀ k : ℤ, Continuous fun θ => char k θ • f θ := fun k => (continuous_char k).smul hf
  have h2 : ∀ s ∈ range (M + 1), IntervalIntegrable
      (fun θ => (char (-(n - s)) θ • f θ) * q s) volume 0 1 := fun s _ =>
    ((hc _).mul continuous_const).intervalIntegrable _ _
  rw [coef, intervalIntegral.integral_congr fun θ _ => h1 θ,
    intervalIntegral.integral_finsetSum h2, conv,
    tsum_eq_sum_range (M := M + 1)]
  · refine sum_congr rfl fun s _ => ?_
    rw [coef]
    exact (((ContinuousLinearMap.mul ℂ 𝔸).flip (q s)).intervalIntegral_comp_comm
      ((hc _).intervalIntegrable _ _))
  · intro k hk
    rw [hq k (by push_cast at hk; omega), mul_zero]

/-- The coefficients of a constant function. -/
theorem coef_const (a : 𝔸) : coef (fun _ : ℝ => a) = Pi.single 0 a := by
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coef, char_zero]
  · have h := coef_deriv (f := fun _ : ℝ => a) contDiff_const rfl k
    have h0 : coef (deriv fun _ : ℝ => a) k = 0 := by simp [coef]
    rw [Pi.single_eq_of_ne hk]
    refine (smul_eq_zero.1 (h.symm.trans h0)).resolve_left ?_
    simp [Real.pi_ne_zero, hk]

omit [CompleteSpace 𝔸] in
/-- The coefficients of the opposite of a function. -/
theorem coef_neg (f : ℝ → 𝔸) : coef (fun θ => -f θ) = -coef f := by
  funext k
  simp [coef]

section Inverse

variable {M : ℕ} {q dq dq' : ℤ → 𝔸} {r : ℝ → 𝔸} (hq : IsPolynomial M q) (hdq : IsPolynomial M dq)
  (hdq' : IsPolynomial M dq') (hr : IsSmoothLoop r) (hqr : ∀ θ, poly M q θ * r θ = 1)
  (hrq : ∀ θ, r θ * poly M q θ = 1)

include hq hdq hr hqr hrq

/-- The coefficients of the inverse of a polynomial on the circle and of its derivative. -/
theorem isVariation_coef :
    IsVariation M q (coef r) dq (coef fun θ => -(r θ * poly M dq θ * r θ)) where
  isPolynomial := hq
  summable := hr.summable
  conv_inv := by
    rw [← coef_poly_mul hq hr.contDiff.continuous, ← coef_const]
    exact congrArg coef (funext hqr)
  inv_conv := by
    rw [← coef_mul_poly hq hr.contDiff.continuous, ← coef_const]
    exact congrArg coef (funext hrq)
  isPolynomial' := hdq
  summable' := by
    simpa only [coef_neg, Pi.neg_apply, norm_neg] using
      ((hr.mul (isSmoothLoop_poly M dq)).mul hr).summable
  conv_add := by
    rw [← coef_poly_mul hdq hr.contDiff.continuous, ← coef_poly_mul hq
      ((hr.mul (isSmoothLoop_poly M dq)).mul hr).neg.contDiff.continuous]
    have h : (fun θ => poly M q θ * -(r θ * poly M dq θ * r θ)) =
        fun θ => -(poly M dq θ * r θ) := funext fun θ => by
      rw [mul_neg, ← mul_assoc, ← mul_assoc, hqr, one_mul]
    rw [h, coef_neg, add_neg_cancel]
  add_conv := by
    rw [← coef_mul_poly hdq hr.contDiff.continuous, ← coef_mul_poly hq
      ((hr.mul (isSmoothLoop_poly M dq)).mul hr).neg.contDiff.continuous]
    have h : (fun θ => -(r θ * poly M dq θ * r θ) * poly M q θ) =
        fun θ => -(r θ * poly M dq θ) := funext fun θ => by
      rw [neg_mul, mul_assoc _ (r θ), hrq, mul_one]
    rw [h, coef_neg, neg_add_cancel]

omit hdq in
/-- The coefficients of the inverse of a polynomial times a smooth function. -/
theorem coef_inv_mul {f : ℝ → 𝔸} (hf : IsSmoothLoop f) :
    coef (fun θ => r θ * f θ) = conv (coef r) (coef f) := by
  have h1 : conv q (coef fun θ => r θ * f θ) = coef f := by
    rw [← coef_poly_mul hq (hr.mul hf).contDiff.continuous]
    exact congrArg coef (funext fun θ => by rw [← mul_assoc, hqr, one_mul])
  have h2 : conv (coef r) q = Pi.single 0 1 := by
    rw [← coef_mul_poly hq hr.contDiff.continuous, ← coef_const]
    exact congrArg coef (funext hrq)
  rw [← h1, ← conv_assoc hr.summable hq.summable (hr.mul hf).summable, h2, conv_single_zero]

include hdq' in
/-- **The trace of the commutator** of two derivatives of the Toeplitz idempotent on its image: the
pairing of the logarithmic derivatives of the polynomial along the circle. -/
theorem sum_trace_sub {τ : 𝔸 →L[ℂ] ℂ} (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    ∑ i ∈ range M, ∑ k ∈ range M,
        τ ((∑ j ∈ range M, conv q (negShift (coef r) j) i *
          column q (coef r) dq (coef fun θ => -(r θ * poly M dq θ * r θ)) k j) *
            column q (coef r) dq' (coef fun θ => -(r θ * poly M dq' θ * r θ)) i k) -
      ∑ i ∈ range M, ∑ k ∈ range M,
        τ ((∑ j ∈ range M, conv q (negShift (coef r) j) i *
          column q (coef r) dq' (coef fun θ => -(r θ * poly M dq' θ * r θ)) k j) *
            column q (coef r) dq (coef fun θ => -(r θ * poly M dq θ * r θ)) i k) =
      -(2 * π * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..1, τ (r θ * poly M dq θ * deriv (fun θ => r θ * poly M dq' θ) θ) := by
  have H := isVariation_coef hq hdq hr hqr hrq
  have H' := isVariation_coef hq hdq' hr hqr hrq
  have ha := hr.mul (isSmoothLoop_poly M dq)
  have ha' := hr.mul (isSmoothLoop_poly M dq')
  have e := coef_mul_poly hdq hr.contDiff.continuous
  have e' := coef_mul_poly hdq' hr.contDiff.continuous
  let F : ℤ → ℂ := fun k => τ (coef (fun θ => r θ * poly M dq' θ) k *
    coef (fun θ => r θ * poly M dq θ) (-k))
  have hF : Summable fun k : ℤ => |(k : ℝ)| * ‖F k‖ := by
    obtain ⟨C, hC⟩ := ha.exists_norm_le
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (ha'.summable_abs_mul.mul_left (‖τ‖ * C))
    have h : ‖F k‖ ≤ ‖τ‖ * (‖coef (fun θ => r θ * poly M dq' θ) k‖ * C) :=
      (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_coef_le (fun θ _ => hC θ) _) (norm_nonneg _)))
          (norm_nonneg _))
    calc _ ≤ |(k : ℝ)| * (‖τ‖ * (‖coef (fun θ => r θ * poly M dq' θ) k‖ * C)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have h1 := H.sum_trace H' (τ := τ.toLinearMap.toAddMonoidHom) τ.continuous hτ
  have h2 := H'.sum_trace H (τ := τ.toLinearMap.toAddMonoidHom) τ.continuous hτ
  have h3 : ∫ θ in (0 : ℝ)..1, τ (r θ * poly M dq θ * deriv (fun θ => r θ * poly M dq' θ) θ) =
      2 * π * Complex.I * ∑' k : ℤ, k * F k := by
    have hi : ∫ θ in (0 : ℝ)..1, r θ * poly M dq θ * deriv (fun θ => r θ * poly M dq' θ) θ =
        coef (fun θ => r θ * (poly M dq θ * deriv (fun θ => r θ * poly M dq' θ) θ)) 0 := by
      simp only [coef, neg_zero, char_zero, one_smul, mul_assoc]
    have hs := summable_norm_conv_term (summable_norm_conv hr.summable hdq.summable)
      ha'.deriv.summable 0
    have hc : Continuous fun θ => r θ * poly M dq θ * deriv (fun θ => r θ * poly M dq' θ) θ :=
      ha.contDiff.continuous.mul ha'.deriv.contDiff.continuous
    rw [τ.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), hi,
      coef_inv_mul hq hr hqr hrq ((isSmoothLoop_poly M dq).mul ha'.deriv),
      coef_poly_mul hdq ha'.deriv.contDiff.continuous,
      ← conv_assoc hr.summable hdq.summable ha'.deriv.summable, conv, τ.map_tsum hs.of_norm,
      ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h := coef_deriv (ha'.contDiff.of_le (by simp)) (by simpa using ha'.periodic 0) k
    rw [h, mul_smul_comm, map_smul, hτ, ← e, zero_sub, smul_eq_mul]
    ring
  have h4 : ∀ p m : ℤ, F (p - m) = τ (conv (coef r) dq' (p - m) * conv (coef r) dq (m - p)) :=
    fun p m => by rw [← e, ← e', ← neg_sub p m]
  have h5 : ∀ p m : ℤ, F (-(p - m)) = τ (conv (coef r) dq (p - m) * conv (coef r) dq' (m - p)) :=
    fun p m => by rw [← e, ← e', hτ, neg_sub, ← neg_sub m p]
  have hF' : Summable fun k : ℤ => |(k : ℝ)| * ‖F (-k)‖ :=
    ((Equiv.neg ℤ).summable_iff.2 hF).congr fun k => by simp
  have h6 := tsum_tsum_difference hF
  have h7 := tsum_tsum_difference (F := fun k => F (-k)) hF'
  simp only [h4] at h6
  simp only [h5] at h7
  have h8 : ∑' k : ℤ, (k.toNat : ℂ) * F (-k) = ∑' k : ℤ, ((-k).toNat : ℂ) * F k := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    simp
  have hb : ∀ m : ℤ → ℕ, (∀ k, (m k : ℤ) ≤ |k|) → Summable fun k => (m k : ℂ) * F k := fun m hm =>
    Summable.of_norm_bounded hF fun k => by
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le]
      exact hm k
  have h9 : ∑' k : ℤ, (k.toNat : ℂ) * F k - ∑' k : ℤ, ((-k).toNat : ℂ) * F k =
      ∑' k : ℤ, (k : ℂ) * F k := by
    rw [← (hb Int.toNat fun k => by
        rw [Int.ofNat_toNat]
        exact max_le (le_abs_self k) (abs_nonneg k)).tsum_sub (hb (fun k => (-k).toNat) fun k => by
        rw [Int.ofNat_toNat]
        exact max_le (neg_le_abs k) (abs_nonneg k))]
    refine tsum_congr fun k => ?_
    rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-k).toNat, ← Int.cast_sub,
      Int.toNat_sub_toNat_neg]
  refine (congrArg₂ (· - ·) (h1.trans (congrArg Neg.neg h6))
    (h2.trans (congrArg Neg.neg h7))).trans ?_
  rw [h3, h8, ← h9, ← mul_assoc, neg_mul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  ring

end Inverse

end FurtherTheory.Faithful.Wiener
