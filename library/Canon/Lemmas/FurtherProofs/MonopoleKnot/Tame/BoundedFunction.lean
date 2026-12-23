/-
Bounded functions of smoothing operators in Sobolev spaces of paths.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Product
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bounded functions of smoothing operators

Let `φ` be a smooth function of a real variable with bounded derivatives.  The product of
`φ (A u)`, with a smoothing operator `A`, and `w` is bounded by `w` in every order, as long as
`u` is bounded.

## Main definition

* `FurtherProofs.MonopoleKnot.IsBoundedSmooth φ`: all derivatives are bounded.

## Main result

* `FurtherProofs.MonopoleKnot.IsScale.exists_pathSize_comp_smul_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A smooth function all of whose derivatives are bounded. -/
structure IsBoundedSmooth (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  exists_le : ∀ n, ∃ C : ℝ, ∀ x, |iteratedDeriv n φ x| ≤ C

theorem IsBoundedSmooth.deriv {φ : ℝ → ℝ} (h : IsBoundedSmooth φ) : IsBoundedSmooth (deriv φ) where
  contDiff := (contDiff_infty_iff_deriv.1 h.contDiff).2
  exists_le n := by simpa only [iteratedDeriv_succ'] using h.exists_le (n + 1)

/-- Cosines of affine functions have bounded derivatives. -/
theorem isBoundedSmooth_cos (a b : ℝ) : IsBoundedSmooth fun t => Real.cos (a * t + b) where
  contDiff := by fun_prop
  exists_le n := by
    have h : iteratedDeriv n (fun t => Real.cos (a * t + b)) =
        fun t => a ^ n * Real.cos (a * t + b + n * (Real.pi / 2)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        funext t
        have h1 := ((((hasDerivAt_id t).const_mul a).add_const (b + n * (Real.pi / 2))).cos.const_mul
          (a ^ n)).deriv
        simp only [id_eq, mul_one, ← add_assoc] at h1
        rw [iteratedDeriv_succ, ih, h1]
        push_cast
        rw [add_one_mul, ← add_assoc, Real.cos_add_pi_div_two]
        ring
    refine ⟨|a| ^ n, fun x => ?_⟩
    rw [h, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem IsBoundedSmooth.exists_abs_le {φ : ℝ → ℝ} (h : IsBoundedSmooth φ) :
    ∃ C : ℝ≥0, ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_le 0
  exact ⟨C.toNNReal, fun x => le_trans (by simpa using hC x) (Real.le_coe_toNNReal C)⟩

theorem IsBoundedSmooth.exists_lipschitzWith {φ : ℝ → ℝ} (h : IsBoundedSmooth φ) :
    ∃ C : ℝ≥0, LipschitzWith C φ := by
  obtain ⟨C, hC⟩ := h.deriv.exists_abs_le
  exact ⟨C, lipschitzWith_of_nnnorm_deriv_le (h.contDiff.differentiable (by simp)) hC⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {ρ : Measure (ℝ × Y)}
  {D : Finset (Option (Fin 3))} {c : ℕ} [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- **Bounded functions of smoothing operators** as coefficients. -/
theorem IsScale.exists_pathSize_comp_smul_le (hρ : IsScale e W ρ D c) {j k : ℕ} (hjk : j ≤ k)
    (hck : c ≤ k) {A : (Y → W) → Y → ℝ} (hA : IsSmoothing e A) (R : ℝ≥0) {φ : ℝ → ℝ}
    (hφ : IsBoundedSmooth φ) :
    ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
      pathSize e ρ D k u ≤ R →
      pathSize e ρ D j (fun t y => φ (A (u t) y) • w t y) ≤ C * pathSize e ρ D j w := by
  have h0 : ∀ {φ : ℝ → ℝ}, IsBoundedSmooth φ → ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W,
      ∫⁻ p, ‖φ (A (u p.1) p.2) • w p.1 p.2‖ₑ ^ 2 ∂ρ ≤ C * ∫⁻ p, ‖w p.1 p.2‖ₑ ^ 2 ∂ρ := by
    intro φ hφ
    obtain ⟨C, hC⟩ := hφ.exists_le 0
    refine ⟨C.toNNReal ^ 2, fun u w => ?_⟩
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun p => ?_
    rw [ENNReal.coe_pow, ← mul_pow, enorm_smul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC (A (u p.1) p.2))
  induction j generalizing φ with
  | zero =>
    obtain ⟨C, hC⟩ := h0 hφ
    exact ⟨C, fun u w _ _ _ => hC u w⟩
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hjk)
    obtain ⟨C₀, h₀⟩ := h0 hφ
    obtain ⟨C₁, h₁⟩ := ih (by lia) hφ
    obtain ⟨C₂, h₂⟩ := ih (by lia) hφ.deriv
    choose! C₃ h₃ using fun i (hi : i ∈ D) => hρ.exists_pathSize_pathDeriv_smul_le he (j := j)
      (p := k) (q := j + 1) (by lia) (by lia) (by lia) hA hi
    refine ⟨C₀ + ∑ i ∈ D, 2 * (C₁ + C₂ * (C₃ i * R)), fun u w hu hw hR => ?_⟩
    have hAu := hA.isSmoothFunctionFamily he hu
    have hφu : ∀ {φ : ℝ → ℝ}, IsBoundedSmooth φ → IsSmoothFunctionFamily fun t y => φ (A (u t) y) :=
      fun h => h.contDiff.contMDiff.comp hAu
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ((h₀ u w).trans (by gcongr; exact pathSize_zero_le w))
      (Finset.sum_le_sum fun i hi => ?_)
    have h1 : pathDeriv e i (fun t y => φ (A (u t) y) • w t y) = fun t y =>
        φ (A (u t) y) • pathDeriv e i w t y +
          deriv φ (A (u t) y) • pathDeriv e i (fun t => A (u t)) t y • w t y := by
      rw [pathDeriv_smul (hφu hφ) hw, pathDeriv_comp hφ.contDiff hAu]
      simp only [mul_smul]
    have hs := (hAu.pathDeriv he i).smul hw
    rw [h1]
    refine (pathSize_add_le he j ((hφu hφ).smul (hw.pathDeriv he i))
      ((hφu hφ.deriv).smul hs)).trans ?_
    rw [mul_assoc, add_mul]
    gcongr
    · refine (h₁ u _ hu (hw.pathDeriv he i) hR).trans ?_
      gcongr
      exact pathSize_pathDeriv_le hi w
    · refine (h₂ u _ hu hs hR).trans ?_
      rw [mul_assoc, mul_assoc]
      gcongr
      refine (h₃ i hi u w hu hw).trans ?_
      gcongr

end FurtherProofs.MonopoleKnot
