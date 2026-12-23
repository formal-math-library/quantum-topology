/-
Truncation of the Fourier series of families of invertible loops.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.BottTrace
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Truncation.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Truncation of loops

A smooth family of invertible loops in a Banach algebra over a compact set is joined, through
invertible loops, to the partial sums of high degree of its Fourier series.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.hasSum_coef`: the Fourier series of a function with values in a
  Banach space.
* `FurtherTheory.Faithful.Wiener.trunc`, `FurtherTheory.Faithful.Wiener.laurent`: the coefficients
  and the values of a partial sum.
* `FurtherTheory.Faithful.Wiener.exists_truncation`: partial sums of high degree.
-/

open Finset MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful.Wiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The coefficients of the image of a function under a linear map. -/
theorem coef_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : E →L[ℂ] F) {f : ℝ → E} (hf : Continuous f) (k : ℤ) :
    coef (fun θ => φ (f θ)) k = φ (coef f k) := by
  refine (intervalIntegral.integral_congr fun θ _ => ?_).trans (φ.intervalIntegral_comp_comm
    (((continuous_char (-k)).smul hf).intervalIntegrable 0 1))
  exact (map_smul φ _ _).symm

/-- The Fourier series of a continuous function on the unit interval with values in a Banach
space. -/
theorem hasSum_coef {f : ℝ → E} (hf : Continuous f) (h1 : f 1 = f 0)
    (hs : Summable fun k => ‖coef f k‖) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => char k θ • coef f k) (f θ) := by
  have hs' : Summable fun k => char k θ • coef f k :=
    Summable.of_norm (hs.congr fun k => by rw [norm_smul, norm_char, one_mul])
  refine hs'.hasSum_iff.2 ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ => ?_)
  have h := hasSum_coef_complex (f := fun θ => φ (f θ)) (φ.continuous.comp hf) (congrArg φ h1)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [coef_map φ hf]
      exact φ.le_opNorm _) (hs.mul_left ‖φ‖)) hθ
  rw [φ.map_tsum hs', ← h.tsum_eq]
  exact tsum_congr fun k => by rw [map_smul, coef_map φ hf]

/-- The Fourier coefficients of a smooth function on the unit interval whose values and derivatives
at the ends agree. -/
theorem norm_coef_le_of_deriv {f : ℝ → E} {C : ℝ} (hf : ContDiff ℝ ∞ f) (h1 : f 1 = f 0)
    (h2 : deriv f 1 = deriv f 0) (hC : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv f) θ‖ ≤ C) {k : ℤ}
    (hk : k ≠ 0) : ‖coef f k‖ ≤ C / (2 * π) ^ 2 * (1 / (k : ℝ) ^ 2) := by
  have hf' := (contDiff_infty_iff_deriv.1 hf).2
  have h := norm_coef_le hC k
  rw [coef_deriv (hf'.of_le (by simp)) h2, coef_deriv (hf.of_le (by simp)) h1, smul_smul, norm_smul,
    show ‖(2 * π * k * Complex.I * (2 * π * k * Complex.I) : ℂ)‖ = (2 * π) ^ 2 * (k : ℝ) ^ 2 by
      have : (2 * π * k * Complex.I * (2 * π * k * Complex.I) : ℂ) =
          ((-((2 * π) ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast
        linear_combination (4 * π ^ 2 * k ^ 2 : ℂ) * Complex.I_sq
      rw [this, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]] at h
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
  linarith

/-- The coefficients from `-m` to `m` of a function on the circle, as those of a polynomial. -/
def trunc (m : ℕ) (f : ℝ → E) (k : ℤ) : E := if 0 ≤ k ∧ k ≤ 2 * m then coef f (k - m) else 0

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- A partial sum is a polynomial. -/
theorem isPolynomial_trunc (m : ℕ) (f : ℝ → 𝔸) : IsPolynomial (2 * m) (trunc m f) := fun k hk =>
  if_neg (by push_cast at hk; omega)

/-- The values of a partial sum of the Fourier series of a function on the circle. -/
def laurent (m : ℕ) (f : ℝ → 𝔸) (θ : ℝ) : 𝔸 := char (-m) θ • poly (2 * m) (trunc m f) θ

theorem laurent_eq (m : ℕ) (f : ℝ → 𝔸) (θ : ℝ) : laurent m f θ =
    ∑ s ∈ range (2 * m + 1), char (s - m) θ • coef f (s - m) := by
  rw [laurent, poly, smul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [trunc, if_pos (by omega), smul_smul, ← char_add, neg_add_eq_sub]

variable [CompleteSpace 𝔸]

/-- The derivative of a family of functions on the line along the line. -/
theorem deriv_snd {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : V × ℝ → E} {x : V} {θ : ℝ} (hu : DifferentiableAt ℝ u (x, θ)) :
    deriv (fun θ => u (x, θ)) θ = fderiv ℝ u (x, θ) (0, 1) :=
  (hu.hasFDerivAt.comp_hasDerivAt (f := fun θ => (x, θ)) θ
    ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))).deriv

/-- **Truncation** of the Fourier series of a family of invertible loops over a compact set: the
segment from the loop to a partial sum of high degree consists of invertible loops. -/
theorem exists_truncation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Set V}
    (hR : IsCompact R) {u : V × ℝ → 𝔸}
    (hu : ∀ x ∈ R, ∀ θ, ContDiffAt ℝ ∞ u (x, θ) ∧ IsUnit (u (x, θ)))
    (h1 : ∀ x ∈ R, u (x, 1) = u (x, 0))
    (h2 : ∀ x ∈ R, fderiv ℝ u (x, 1) (0, 1) = fderiv ℝ u (x, 0) (0, 1)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ R, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      IsUnit ((1 - s) • u (x, θ) + s • laurent m (fun θ => u (x, θ)) θ) := by
  let D1 : V × ℝ → 𝔸 := fun z => fderiv ℝ u z (0, 1)
  let D2 : V × ℝ → 𝔸 := fun z => fderiv ℝ D1 z (0, 1)
  have hD1 : ∀ x ∈ R, ∀ θ, ContDiffAt ℝ ∞ D1 (x, θ) := fun x hx θ =>
    ((hu x hx θ).1.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hD2 : ∀ x ∈ R, ∀ θ, ContDiffAt ℝ ∞ D2 (x, θ) := fun x hx θ =>
    ((hD1 x hx θ).fderiv_right (by simp)).clm_apply contDiffAt_const
  obtain ⟨C, hC⟩ := (hR.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := R ×ˢ Set.Icc (0 : ℝ) 1) (f := D2)
    fun z hz => (hD2 z.1 hz.1 z.2).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (hR.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := R ×ˢ Set.Icc (0 : ℝ) 1) (f := fun z => Ring.inverse (u z)) fun z hz => by
      obtain ⟨a, ha⟩ := (hu z.1 hz.1 z.2).2
      exact ((ha ▸ NormedRing.inverse_continuousAt a : ContinuousAt Ring.inverse (u z)).comp
        (hu z.1 hz.1 z.2).1.continuousAt).continuousWithinAt
  let b : ℤ → ℝ := fun k => C / (2 * π) ^ 2 * (1 / (k : ℝ) ^ 2)
  have hb : Summable b := ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two).mul_left _
  have hK0 : 0 < |K| + 1 := by positivity
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1
    ((tendsto_tsum_compl_atTop_zero b).eventually (gt_mem_nhds (inv_pos.2 hK0)))
  let m := s₀.sup Int.natAbs + 1
  let e : ℕ ↪ ℤ := ⟨fun s => s - m, fun s t h => by simpa using h⟩
  let S := (range (2 * m + 1)).map e
  have hS : s₀ ≤ S := fun k hk => by
    have hk' : k.natAbs ≤ s₀.sup Int.natAbs := le_sup hk
    refine mem_map.2 ⟨(k + m).toNat, ?_, ?_⟩
    · rw [mem_range]
      omega
    · change ((k + m).toNat : ℤ) - m = k
      omega
  have hS0 : (0 : ℤ) ∈ S := mem_map.2 ⟨m, by rw [mem_range]; omega, sub_self _⟩
  refine ⟨m, by omega, fun x hx s hs θ hθ => ?_⟩
  have hd : ∀ θ, deriv (fun θ => u (x, θ)) θ = D1 (x, θ) := fun θ =>
    deriv_snd ((hu x hx θ).1.differentiableAt (by simp))
  have hd2 : ∀ θ, deriv (deriv fun θ => u (x, θ)) θ = D2 (x, θ) := fun θ => by
    rw [funext hd]
    exact deriv_snd ((hD1 x hx θ).differentiableAt (by simp))
  have hf : ContDiff ℝ ∞ fun θ => u (x, θ) := contDiff_iff_contDiffAt.2 fun θ =>
    (hu x hx θ).1.comp θ (contDiffAt_const.prodMk contDiffAt_id)
  have hk : ∀ k : ℤ, k ≠ 0 → ‖coef (fun θ => u (x, θ)) k‖ ≤ b k := fun k hk =>
    norm_coef_le_of_deriv hf (h1 x hx) (by rw [hd, hd]; exact h2 x hx)
      (fun θ hθ => by rw [hd2]; exact hC (x, θ) ⟨hx, hθ⟩) hk
  have hsum : Summable fun k => ‖coef (fun θ => u (x, θ)) k‖ :=
    Summable.of_norm_bounded_eventually hb ((Set.finite_singleton (0 : ℤ)).subset fun k h => by
      by_contra h0
      exact h ((norm_norm _).le.trans (hk k h0)))
  have hu' := hasSum_coef hf.continuous (h1 x hx) hsum hθ
  have htail : ‖∑ k ∈ S, char k θ • coef (fun θ => u (x, θ)) k - u (x, θ)‖ < (|K| + 1)⁻¹ := by
    have h := hu'.summable.sum_add_tsum_subtype_compl S
    rw [hu'.tsum_eq] at h
    rw [← h, ← norm_neg, neg_sub, add_sub_cancel_left]
    refine (tsum_of_norm_bounded ((hb.subtype _).hasSum) fun k => ?_).trans_lt (hs₀ S hS)
    rw [norm_smul, norm_char, one_mul]
    exact hk _ fun h0 => k.2 (h0 ▸ hS0)
  have hS' : ∑ j ∈ range (2 * m + 1), char (j - m) θ • coef (fun θ => u (x, θ)) (j - m) =
      ∑ k ∈ S, char k θ • coef (fun θ => u (x, θ)) k :=
    (sum_map _ e fun k => char k θ • coef (fun θ => u (x, θ)) k).symm
  rw [laurent_eq, hS']
  set T := ∑ k ∈ S, char k θ • coef (fun θ => u (x, θ)) k
  let w := -(s • (Ring.inverse (u (x, θ)) * (T - u (x, θ))))
  have hw : ‖w‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    calc _ ≤ 1 * (|K| * ‖T - u (x, θ)‖) := mul_le_mul hs.2 ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right ((hK (x, θ) ⟨hx, hθ⟩).trans (le_abs_self K)) (norm_nonneg _)))
          (norm_nonneg _) zero_le_one
      _ ≤ |K| * (|K| + 1)⁻¹ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left htail.le (abs_nonneg K)
      _ < 1 := by
          rw [mul_inv_lt_iff₀ hK0]
          linarith
  have h : (1 - s) • u (x, θ) + s • T = u (x, θ) * (1 - w) := by
    rw [mul_sub, mul_one, mul_neg, sub_neg_eq_add, mul_smul_comm, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hu x hx θ).2, one_mul]
    module
  rw [h]
  exact (hu x hx θ).2.mul (isUnit_one_sub_of_norm_lt_one hw)

end FurtherTheory.Faithful.Wiener
