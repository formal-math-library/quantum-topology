/-
Cutoffs of product form on the half-space.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.LogCutoff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cutoffs on the half-space

A product of a wide cutoff along the boundary and a cutoff on the logarithmic scale refutes a
weighted Hardy inequality on the half-space `x 3 > 0`.

## Main results

* `FurtherTheorems.NahmPole.not_forall_integral_halfSpace_le`: the inequality fails.
-/

open Set Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.NahmPole

/-- Weighted integrals of the square of a product. -/
theorem integral_weight_mul_prod (w : ℝ → ℝ) (f : Fin 4 → ℝ → ℝ) :
    ∫ x : Fin 4 → ℝ, w (x 3) * (∏ i, f i (x i)) ^ 2 =
      (∫ s, f 0 s ^ 2) * (∫ s, f 1 s ^ 2) * (∫ s, f 2 s ^ 2) * ∫ s, w s * f 3 s ^ 2 := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (![fun s => f 0 s ^ 2, fun s => f 1 s ^ 2, fun s => f 2 s ^ 2, fun s => w s * f 3 s ^ 2] :
      Fin 4 → ℝ → ℝ)
  simp only [Fin.prod_univ_four] at h ⊢
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  simp
  ring

/-- The partial derivatives of a product. -/
theorem fderiv_prod_single {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (fun x : ι → ℝ => ∏ j, f j (x j)) x (Pi.single i 1) =
      ∏ j, Function.update f i (deriv (f i)) j (x j) := by
  have h : ∀ j, HasFDerivAt (fun x : ι → ℝ => f j (x j))
      (deriv (f j) (x j) • ContinuousLinearMap.proj (R := ℝ) j) x := fun j =>
    (hf j (x j)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply j x)
  have h' := HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => h j
  rw [show fderiv ℝ (fun x : ι → ℝ => ∏ j, f j (x j)) x = _ from h'.fderiv, sum_apply,
    Fintype.sum_eq_single i fun j hj => by simp [hj],
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, Function.update f i (deriv (f i)) j (x j) =
      ∏ j ∈ Finset.univ.erase i, f j (x j) := Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp [h1, mul_comm]

/-- **A weighted Hardy inequality on the half-space fails.** -/
theorem not_forall_integral_halfSpace_le {p : ℝ} (hp : 0 ≤ p) (C : ℝ) :
    ¬∀ θ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ {x | 0 < x 3} →
      ∫ x, x 3 ^ (p + 1) * exp (-2 * x 3) * θ x ^ 2 ≤
        C * ∑ i, ∫ x, x 3 ^ (p + 1) * (1 + x 3) ^ 2 * exp (-2 * x 3) *
          fderiv ℝ θ x (Pi.single i 1) ^ 2 := by
  intro H
  refine not_forall_integral_le hp C fun h hh hs hpos => ?_
  -- a cutoff along the boundary
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  set H0 := ∫ s, s ^ (p + 1) * exp (-2 * s) * h s ^ 2
  set H1 := ∫ s, s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * h s ^ 2
  set H2 := ∫ s, s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s) * deriv h s ^ 2
  set a := ∫ s, χ s ^ 2
  set b := ∫ s, deriv χ s ^ 2
  have ha : 0 < a := (hχ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (χ.hasCompactSupport.comp_left (g := fun y => y ^ 2) (by simp)) (fun s => sq_nonneg _)
    (x := 0) (by simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])
  have key : ∀ R : ℝ, 1 ≤ R → H0 ≤ C * (3 * b / a * H1) * (R ^ 2)⁻¹ + C * H2 := fun R hR => by
    have hR0 : 0 < R := one_pos.trans_le hR
    set g : ℝ → ℝ := fun s => χ (R⁻¹ * s)
    have hg : ContDiff ℝ ∞ g := hχ.comp (contDiff_const.mul contDiff_id)
    have hgs : HasCompactSupport g := χ.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft₀ R⁻¹ (inv_ne_zero hR0.ne'))
    have hgd : deriv g = fun s => R⁻¹ * deriv χ (R⁻¹ * s) := by
      funext s
      simpa using deriv_comp_mul_left (𝕜 := ℝ) R⁻¹ χ s
    have hga : ∫ s, g s ^ 2 = R * a := by
      simpa [abs_of_pos hR0] using Measure.integral_comp_mul_left (fun s => χ s ^ 2) R⁻¹
    have hgb : ∫ s, deriv g s ^ 2 = R⁻¹ * b := by
      have h1 : ∫ s, deriv χ (R⁻¹ * s) ^ 2 = R * b := by
        simpa [abs_of_pos hR0] using Measure.integral_comp_mul_left (fun s => deriv χ s ^ 2) R⁻¹
      simp only [hgd, mul_pow, integral_const_mul, h1]
      field_simp
    set f : Fin 4 → ℝ → ℝ := ![g, g, g, h]
    have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by fin_cases i <;> assumption
    have hfs : tsupport (fun x : Fin 4 → ℝ => ∏ i, f i (x i)) ⊆ univ.pi fun i => tsupport (f i) :=
      closure_minimal (fun x hx i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 hx i
        (Finset.mem_univ i))) (isClosed_set_pi fun i _ => isClosed_tsupport _)
    have hfc : ∀ i, HasCompactSupport (f i) := fun i => by fin_cases i <;> assumption
    have key := H (fun x => ∏ i, f i (x i))
      (contDiff_prod fun i _ => (hf i).comp (contDiff_apply ℝ ℝ i))
      ((isCompact_univ_pi hfc).of_isClosed_subset (isClosed_tsupport _) hfs)
      fun x hx => hpos (hfs hx 3 (mem_univ 3))
    simp only [fderiv_prod_single fun i => (hf i).differentiable (by simp),
      integral_weight_mul_prod (fun s => s ^ (p + 1) * exp (-2 * s)),
      integral_weight_mul_prod (fun s => s ^ (p + 1) * (1 + s) ^ 2 * exp (-2 * s)),
      Fin.sum_univ_four] at key
    simp only [f, Matrix.cons_val, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, hga, hgb] at key
    change R * a * (R * a) * (R * a) * H0 ≤ C * (R⁻¹ * b * (R * a) * (R * a) * H1 +
      R * a * (R⁻¹ * b) * (R * a) * H1 + R * a * (R * a) * (R⁻¹ * b) * H1 +
      R * a * (R * a) * (R * a) * H2) at key
    refine le_of_mul_le_mul_left (key.trans_eq ?_) (by positivity)
    field_simp
    ring
  have hlim : Tendsto (fun R : ℝ => C * (3 * b / a * H1) * (R ^ 2)⁻¹ + C * H2) atTop
      (𝓝 (C * (3 * b / a * H1) * 0 + C * H2)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul _).add_const _
  rw [mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono key)

end FurtherTheorems.NahmPole
