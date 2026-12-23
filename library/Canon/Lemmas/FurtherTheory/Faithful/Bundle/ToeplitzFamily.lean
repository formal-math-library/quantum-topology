/-
Families of Toeplitz idempotents.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopForm
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Truncation
import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Families of Toeplitz idempotents

The Toeplitz idempotent of a polynomial that is invertible on the circle has entries that depend
smoothly on the polynomial and are carried to each other by the automorphisms of the algebra.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.toeplitz`: the entries of the idempotent.
* `FurtherTheory.Faithful.Wiener.sum_toeplitz_mul`: it is idempotent.
* `FurtherTheory.Faithful.Wiener.sum_toeplitz_self`: the sum of the diagonal entries.
* `FurtherTheory.Faithful.Wiener.fderiv_toeplitz`: the derivatives of the entries.
-/

open Finset MeasureTheory
open scoped ContDiff Real Topology

noncomputable section

namespace FurtherTheory.Faithful.Wiener

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {M : ℕ} {q : ℤ → 𝔸}

omit [CompleteSpace 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- The convolution of a polynomial with a sequence. -/
theorem IsPolynomial.conv_eq_sum (hq : IsPolynomial M q) (f : ℤ → 𝔸) (n : ℤ) :
    conv q f n = ∑ s ∈ range (M + 1), q s * f (n - s) := by
  rw [conv, ← (Equiv.subLeft n).tsum_eq, tsum_eq_sum_range (M := M + 1)]
  · exact sum_congr rfl fun s _ => by rw [Equiv.subLeft_apply, sub_sub_cancel]
  · intro k hk
    rw [Equiv.subLeft_apply, sub_sub_cancel, hq k (by push_cast at hk; omega), zero_mul]

/-- The entries of the Toeplitz idempotent of a polynomial of degree `M`. -/
def toeplitz (M : ℕ) (q : ℤ → 𝔸) (i j : ℤ) : 𝔸 :=
  conv q (negShift (coef fun θ => Ring.inverse (poly M q θ)) j) i

/-- The inverse of an invertible smooth loop. -/
theorem IsSmoothLoop.inverse {f : ℝ → 𝔸} (hf : IsSmoothLoop f) (hu : ∀ θ, IsUnit (f θ)) :
    IsSmoothLoop fun θ => Ring.inverse (f θ) where
  contDiff := contDiff_iff_contDiffAt.2 fun θ =>
    ContDiffAt.ringInverse' hf.contDiff.contDiffAt (hu θ)
  periodic θ := by simp only [hf.periodic θ]

section Idempotent

variable (hq : IsPolynomial M q) (hu : ∀ θ, IsUnit (poly M q θ))

include hq hu

/-- The matrix of the entries is idempotent. -/
theorem sum_toeplitz_mul (i : ℤ) {k : ℕ} :
    ∑ j ∈ range M, toeplitz M q i j * toeplitz M q j k = toeplitz M q i k := by
  have hr := (isSmoothLoop_poly M q).inverse hu
  have H := isVariation_coef (dq := 0) hq (fun _ _ => rfl) hr
    (fun θ => Ring.mul_inverse_cancel _ (hu θ)) fun θ => Ring.inverse_mul_cancel _ (hu θ)
  have hs := summable_norm_negShift hr.summable k
  refine (H.sum_mul_column i fun l hl => ?_).trans ?_
  · rcases hl with hl | hl
    · rw [hq.conv_negShift_of_neg _ _ hl, H.conv_inv, Pi.single_eq_of_ne (by omega)]
    · exact hq.conv_negShift_of_le _ _ hl
  · rw [← conv_assoc hr.summable hq.summable hs, H.inv_conv, conv_single_zero, toeplitz]
    congr 1
    funext l
    by_cases hl : l < 0
    · rw [negShift_of_neg hl, sub_zero]
    · rw [negShift_of_nonneg (not_lt.1 hl), negShift_of_nonneg (not_lt.1 hl)]

/-- The sum of the diagonal entries of the idempotent. -/
theorem sum_toeplitz_self : ∑ i ∈ range M, toeplitz M q i i = (2 * π * Complex.I : ℂ)⁻¹ •
    ∫ θ in (0 : ℝ)..1, deriv (poly M q) θ * Ring.inverse (poly M q θ) := by
  have hr := (isSmoothLoop_poly M q).inverse hu
  have h1 : ∀ i ∈ range M, toeplitz M q i i = ∑ s ∈ range (M + 1), if i < s then
      q s * coef (fun θ => Ring.inverse (poly M q θ)) (-s) else 0 := fun i _ => by
    rw [toeplitz, hq.conv_eq_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : i < s
    · rw [negShift_of_neg (by omega), if_pos h, sub_sub_cancel_left]
    · rw [negShift_of_nonneg (by omega), if_neg h, mul_zero]
  have h2 : ∀ s ∈ range (M + 1), (∑ i ∈ range M, if i < s then
      q s * coef (fun θ => Ring.inverse (poly M q θ)) (-s) else 0) =
      (s : ℂ) • (q s * coef (fun θ => Ring.inverse (poly M q θ)) (-s)) := fun s hs => by
    have hc : {i ∈ range M | i < s} = range s := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      rw [mem_range] at hs
      omega
    rw [← sum_filter, sum_const, hc, card_range, Nat.cast_smul_eq_nsmul]
  have h3 : ∀ θ, deriv (poly M q) θ * Ring.inverse (poly M q θ) = ∑ s ∈ range (M + 1),
      (2 * π * Complex.I * s : ℂ) • (q s * (char (-(-s)) θ • Ring.inverse (poly M q θ))) := by
    intro θ
    have h : deriv (poly M q) θ =
        ∑ s ∈ range (M + 1), (2 * π * Complex.I * s * char s θ : ℂ) • q s :=
      (HasDerivAt.fun_sum fun (s : ℕ) _ => ((hasDerivAt_char s θ).smul_const (q s)).congr_deriv (by
        congr 1
        push_cast
        ring)).deriv
    rw [h, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h4 : ∀ s ∈ range (M + 1), IntervalIntegrable (fun θ => (2 * π * Complex.I * s : ℂ) •
      (q s * (char (-(-s)) θ • Ring.inverse (poly M q θ)))) volume 0 1 := fun s _ =>
    ((continuous_const.mul ((continuous_char _).smul hr.contDiff.continuous)).const_smul
      _).intervalIntegrable _ _
  rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2, intervalIntegral.integral_congr fun θ _ => h3 θ,
    intervalIntegral.integral_finsetSum h4, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [intervalIntegral.integral_smul, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, coef]
  congr 1
  exact ((ContinuousLinearMap.mul ℂ 𝔸 (q s)).intervalIntegral_comp_comm
    (((continuous_char _).smul hr.contDiff.continuous).intervalIntegrable _ _)).symm

end Idempotent

omit [CompleteSpace 𝔸] in
/-- A polynomial that is invertible on a period is invertible on the whole circle. -/
theorem isUnit_poly (hu : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsUnit (poly M q θ)) (θ : ℝ) :
    IsUnit (poly M q θ) := by
  obtain ⟨y, hy, h⟩ := (isSmoothLoop_poly M q).periodic.exists_mem_Ico₀ one_pos θ
  rw [h]
  exact hu y ⟨hy.1, hy.2.le⟩

section Equivariance

variable (φ : 𝔸 ≃A[ℂ] 𝔸)

omit [CompleteSpace 𝔸] in
/-- The values of the image of a polynomial. -/
theorem poly_map (θ : ℝ) : poly M (fun s => φ (q s)) θ = φ (poly M q θ) := by
  simp only [poly, map_sum, map_smul]

/-- The coefficients of the image of a function under an isomorphism. -/
theorem coef_map_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (φ : E ≃L[ℂ] F) (f : ℝ → E) (k : ℤ) :
    coef (fun θ => φ (f θ)) k = φ (coef f k) := by
  simp only [coef, intervalIntegral, ← map_smul, φ.integral_comp_comm, map_sub]

omit [CompleteSpace 𝔸] in
/-- The entries of the idempotent of the image of a polynomial. -/
theorem toeplitz_map (hq : IsPolynomial M q) (i j : ℤ) :
    toeplitz M (fun s => φ (q s)) i j = φ (toeplitz M q i j) := by
  have hq' : IsPolynomial M fun s => φ (q s) := fun k hk => by simp [hq k hk]
  have hc : ∀ k, coef (fun θ => φ (Ring.inverse (poly M q θ))) k =
      φ (coef (fun θ => Ring.inverse (poly M q θ)) k) := fun k =>
    coef_map_equiv φ.toContinuousLinearEquiv _ k
  rw [toeplitz, toeplitz, hq.conv_eq_sum, hq'.conv_eq_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [poly_map, ← map_ringInverse]
  rw [map_mul]
  congr 1
  by_cases hs : i - s < 0
  · rw [negShift_of_neg hs, negShift_of_neg hs, hc]
  · rw [negShift_of_nonneg (not_lt.1 hs), negShift_of_nonneg (not_lt.1 hs), map_zero]

end Equivariance

section Family

variable {𝔸 V : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {M : ℕ} {q : V → ℤ → 𝔸} {x : V}
  (hq : ∀ s, ContDiffAt ℝ ∞ (fun y => q y s) x)

include hq

omit [CompleteSpace 𝔸] in
/-- A smooth family of polynomials. -/
theorem contDiffAt_poly (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : V × ℝ => poly M (q z.1) z.2) (x, θ) :=
  ContDiffAt.sum fun s _ => ((contDiff_char s).contDiffAt.comp (x, θ) contDiffAt_snd).smul
    ((hq s).comp (x, θ) contDiffAt_fst)

omit [CompleteSpace 𝔸] in
/-- The derivative of a family of polynomials along the parameters. -/
theorem fderiv_poly (θ : ℝ) (v : V) :
    fderiv ℝ (fun z : V × ℝ => poly M (q z.1) z.2) (x, θ) (v, 0) =
      poly M (fun s => fderiv ℝ (fun y => q y s) x v) θ := by
  rw [fderiv_left ((contDiffAt_poly hq θ).differentiableAt (by simp))]
  have h1 : HasFDerivAt (fun y => poly M (q y) θ) (∑ s ∈ range (M + 1),
      char s θ • fderiv ℝ (fun y => q y s) x) x :=
    HasFDerivAt.fun_sum fun s _ => ((hq s).differentiableAt (by simp)).hasFDerivAt.fun_const_smul _
  rw [h1.fderiv]
  simp [poly]

variable (hu : ∀ θ, IsUnit (poly M (q x) θ))

include hu

/-- The coefficients of the inverses of a family of polynomials are smooth. -/
theorem contDiffAt_coef_inverse (k : ℤ) :
    ContDiffAt ℝ ∞ (fun y => coef (fun θ => Ring.inverse (poly M (q y) θ)) k) x :=
  contDiffAt_integral (f := fun z : V × ℝ => char (-k) z.2 • Ring.inverse (poly M (q z.1) z.2))
    fun θ _ => ((contDiff_char _).contDiffAt.comp (x, θ) contDiffAt_snd).smul
      (ContDiffAt.ringInverse' (contDiffAt_poly hq θ) (hu θ))

/-- The derivative of the coefficients of the inverses of a family of polynomials. -/
theorem fderiv_coef_inverse (k : ℤ) (v : V) :
    fderiv ℝ (fun y => coef (fun θ => Ring.inverse (poly M (q y) θ)) k) x v =
      coef (fun θ => -(Ring.inverse (poly M (q x) θ) *
        poly M (fun s => fderiv ℝ (fun y => q y s) x v) θ * Ring.inverse (poly M (q x) θ))) k := by
  have h1 := fun θ => ContDiffAt.ringInverse' (contDiffAt_poly hq θ) (hu θ)
  have h0 : ∀ θ, ContDiffAt ℝ ∞ (fun z : V × ℝ => char (-k) z.2 •
      Ring.inverse (poly M (q z.1) z.2)) (x, θ) := fun θ =>
    ((contDiff_char _).contDiffAt.comp (x, θ) contDiffAt_snd).smul (h1 θ)
  refine (fderiv_integral (fun θ _ => (h0 θ).of_le (by simp)) v).trans ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hp := contDiffAt_poly (M := M) hq θ
  have hp' : DifferentiableAt ℝ (fun y => poly M (q y) θ) x :=
    (hp.differentiableAt (by simp)).comp (f := fun y => (y, θ)) x (by fun_prop)
  have hi : DifferentiableAt ℝ (fun y => Ring.inverse (poly M (q y) θ)) x :=
    ((h1 θ).differentiableAt (by simp)).comp (f := fun y => (y, θ)) x (by fun_prop)
  rw [fderiv_left ((h0 θ).differentiableAt (by simp))]
  have h2 := congrArg (fun L : V →L[ℝ] 𝔸 => L v)
    (hi.hasFDerivAt.fun_const_smul (char (-k) θ)).fderiv
  refine h2.trans ?_
  rw [smul_apply, fderiv_ringInverse hp' (hu θ), logForm,
    ← fderiv_left (f := fun z : V × ℝ => poly M (q z.1) z.2) (hp.differentiableAt (by simp)),
    fderiv_poly hq]

/-- The entries of the idempotents of a family of polynomials are smooth. -/
theorem contDiffAt_toeplitz (hp : ∀ y, IsPolynomial M (q y)) (i j : ℤ) :
    ContDiffAt ℝ ∞ (fun y => toeplitz M (q y) i j) x := by
  have h : (fun y => toeplitz M (q y) i j) = fun y => ∑ s ∈ range (M + 1), q y s *
      negShift (coef fun θ => Ring.inverse (poly M (q y) θ)) j (i - s) := funext fun y =>
    (hp y).conv_eq_sum _ _
  rw [h]
  refine ContDiffAt.sum fun s _ => (hq s).mul ?_
  by_cases hs : i - s < 0
  · simp only [negShift_of_neg hs]
    exact contDiffAt_coef_inverse hq hu _
  · simp only [negShift_of_nonneg (not_lt.1 hs)]
    exact contDiffAt_const

/-- The derivatives of the entries of the idempotents of a family of polynomials. -/
theorem fderiv_toeplitz (hp : ∀ y, IsPolynomial M (q y)) (i j : ℤ) (v : V) :
    fderiv ℝ (fun y => toeplitz M (q y) i j) x v =
      column (q x) (coef fun θ => Ring.inverse (poly M (q x) θ))
        (fun s => fderiv ℝ (fun y => q y s) x v)
        (coef fun θ => -(Ring.inverse (poly M (q x) θ) *
          poly M (fun s => fderiv ℝ (fun y => q y s) x v) θ * Ring.inverse (poly M (q x) θ)))
            j i := by
  have h : (fun y => toeplitz M (q y) i j) = fun y => ∑ s ∈ range (M + 1), q y s *
      negShift (coef fun θ => Ring.inverse (poly M (q y) θ)) j (i - s) := funext fun y =>
    (hp y).conv_eq_sum _ _
  have hn : ∀ s : ℤ, HasFDerivAt
      (fun y => negShift (coef fun θ => Ring.inverse (poly M (q y) θ)) j (i - s))
      (if i - s < 0 then
        fderiv ℝ (fun y => coef (fun θ => Ring.inverse (poly M (q y) θ)) (i - s - j)) x else 0) x :=
    fun s => by
      by_cases hs : i - s < 0
      · simp only [negShift_of_neg hs, if_pos hs]
        exact ((contDiffAt_coef_inverse hq hu _).differentiableAt (by simp)).hasFDerivAt
      · simp only [negShift_of_nonneg (not_lt.1 hs), if_neg hs]
        exact hasFDerivAt_const _ _
  have hd : IsPolynomial M fun s => fderiv ℝ (fun y => q y s) x v := fun k hk => by
    simp [hp _ k hk]
  rw [h, (HasFDerivAt.fun_sum fun (s : ℕ) _ => ((hq s).differentiableAt
    (by simp)).hasFDerivAt.fun_mul' (hn s)).fderiv, column, Pi.add_apply, hd.conv_eq_sum,
    (hp x).conv_eq_sum, ← sum_add_distrib, _root_.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [add_comm, add_apply, smul_apply, smul_apply, op_smul_eq_mul, smul_eq_mul]
  congr 2
  by_cases hs : i - s < 0
  · rw [if_pos hs, negShift_of_neg hs, fderiv_coef_inverse hq hu]
  · rw [if_neg hs, negShift_of_nonneg (not_lt.1 hs), zero_apply]

omit [CompleteSpace 𝔸] hu in
/-- The logarithmic derivative of a family of polynomials. -/
theorem logForm_poly (θ : ℝ) (v : V) :
    logForm (fun z : V × ℝ => poly M (q z.1) z.2) (x, θ) (v, 0) =
      Ring.inverse (poly M (q x) θ) * poly M (fun s => fderiv ℝ (fun y => q y s) x v) θ := by
  rw [logForm, fderiv_poly hq]

/-- **The curvature of a family of Toeplitz idempotents** is the pairing of the logarithmic
derivatives of the family of polynomials along the circle. -/
theorem sum_trace_toeplitz (hp : ∀ y, IsPolynomial M (q y)) {τ : 𝔸 →L[ℂ] ℂ}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (v w : V) :
    ∑ i ∈ range M, ∑ k ∈ range M, τ ((∑ j ∈ range M, toeplitz M (q x) i j *
        fderiv ℝ (fun y => toeplitz M (q y) j k) x v) *
          fderiv ℝ (fun y => toeplitz M (q y) k i) x w) -
      ∑ i ∈ range M, ∑ k ∈ range M, τ ((∑ j ∈ range M, toeplitz M (q x) i j *
        fderiv ℝ (fun y => toeplitz M (q y) j k) x w) *
          fderiv ℝ (fun y => toeplitz M (q y) k i) x v) =
      -(2 * π * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..1,
        τ (logForm (fun z : V × ℝ => poly M (q z.1) z.2) (x, θ) (v, 0) *
          fderiv ℝ (fun z => logForm (fun z : V × ℝ => poly M (q z.1) z.2) z (w, 0)) (x, θ)
            (0, 1)) := by
  have hd : ∀ v, IsPolynomial M fun s => fderiv ℝ (fun y => q y s) x v := fun v k hk => by
    simp [hp _ k hk]
  have h := sum_trace_sub (hp x) (hd v) (hd w) ((isSmoothLoop_poly M (q x)).inverse hu)
    (fun θ => Ring.mul_inverse_cancel _ (hu θ)) (fun θ => Ring.inverse_mul_cancel _ (hu θ)) hτ
  simp only [fderiv_toeplitz hq hu hp]
  refine h.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : ∀ θ, logForm (fun z : V × ℝ => poly M (q z.1) z.2) (x, θ) (w, 0) = _ := fun θ =>
    logForm_poly hq θ w
  rw [← deriv_snd ((contDiffAt_logForm (contDiffAt_poly hq θ) (hu θ) _).differentiableAt (by simp)),
    logForm_poly hq, funext h1]

end Family

end FurtherTheory.Faithful.Wiener
