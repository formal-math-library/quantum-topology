/-
Products with smoothing operators in Sobolev spaces of paths.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Smoothing

/-!
# Products with smoothing operators

## Main definition

* `FurtherProofs.MonopoleKnot.IsScale`: measures and directions for which products of the lowest
  order are bounded.

## Main result

* `FurtherProofs.MonopoleKnot.IsScale.exists_pathSize_smul_le`: products of every order.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For the measure `ρ` on times and points and the directions of `D` the product of `A u`, with a
smoothing operator `A`, and `w` is bounded in square mean by the sizes of `u` and `w` of orders
whose sum is at least `c`. -/
structure IsScale (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] (ρ : Measure (ℝ × Y)) (D : Finset (Option (Fin 3))) (c : ℕ) : Prop where
  some_mem : ∀ i, some i ∈ D
  exists_smul_le : ∀ A : (Y → W) → Y → ℝ, IsSmoothing e A → ∀ p q, c ≤ p + q → ∃ C : ℝ≥0,
    ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
      ∫⁻ p, ‖A (u p.1) p.2 • w p.1 p.2‖ₑ ^ 2 ∂ρ ≤
        C * (pathSize e ρ D p u * pathSize e ρ D q w)

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {ρ : Measure (ℝ × Y)}
  {D : Finset (Option (Fin 3))} {c : ℕ} [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- The products with the derivatives of a smoothing operator, from products of the same order. -/
private theorem exists_pathSize_pathDeriv_smul_le_aux (hD : ∀ i, some i ∈ D) {j p q : ℕ}
    (h : ∀ (A : (Y → W) → Y → ℝ) (p' : ℕ), IsSmoothing e A → p ≤ p' → ∃ C : ℝ≥0,
      ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
        pathSize e ρ D j (fun t y => A (u t) y • w t y) ≤
          C * (pathSize e ρ D p' u * pathSize e ρ D q w))
    {A : (Y → W) → Y → ℝ} (hA : IsSmoothing e A) {i : Option (Fin 3)} (hi : i ∈ D) :
    ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
      pathSize e ρ D j (fun t y => pathDeriv e i (fun t => A (u t)) t y • w t y) ≤
        C * (pathSize e ρ D (p + 1) u * pathSize e ρ D q w) := by
  cases i with
  | none =>
    obtain ⟨C, hC⟩ := h A p hA le_rfl
    refine ⟨C, fun u w hu hw => ?_⟩
    have h1 : pathDeriv e none (fun t => A (u t)) = fun t => A (pathDeriv e none u t) :=
      funext fun t => funext fun y => hA.deriv he hu t y
    rw [h1]
    refine (hC _ w (hu.pathDeriv he none) hw).trans ?_
    gcongr
    exact pathSize_pathDeriv_le hi u
  | some i =>
    obtain ⟨A₀, A₁, hA₀, hA₁, hAi⟩ := hA.exists_frameDeriv he i
    obtain ⟨C₀, h₀⟩ := h A₀ (p + 1) hA₀ (Nat.le_succ p)
    choose C₁ h₁ using fun m => h (A₁ m) p (hA₁ m) le_rfl
    refine ⟨2 * (C₀ + 2 ^ 3 * ∑ m, C₁ m), fun u w hu hw => ?_⟩
    have h1 : (fun t y => pathDeriv e (some i) (fun t => A (u t)) t y • w t y) = fun t y =>
        A₀ (u t) y • w t y + ∑ m, A₁ m (pathDeriv e (some m) u t) y • w t y := by
      funext t y
      rw [← Finset.sum_smul, ← add_smul]
      exact congrArg (· • w t y) (hAi _ (hu.contMDiff t) y)
    have hs : ∀ m, IsSmoothFunctionFamily fun t y => A₁ m (pathDeriv e (some m) u t) y • w t y :=
      fun m => ((hA₁ m).isSmoothFunctionFamily he (hu.pathDeriv he (some m))).smul hw
    rw [h1]
    refine (pathSize_add_le he j ((hA₀.isSmoothFunctionFamily he hu).smul hw) (.sum hs)).trans ?_
    push_cast
    rw [mul_assoc, add_mul]
    gcongr
    · exact h₀ u w hu hw
    · refine (pathSize_sum_le he Finset.univ j hs).trans ?_
      rw [mul_assoc, Finset.sum_mul, Finset.card_univ, Fintype.card_fin]
      gcongr with m
      refine (h₁ m _ w (hu.pathDeriv he (some m)) hw).trans ?_
      gcongr
      exact pathSize_pathDeriv_le (hD m) u

/-- **Products with smoothing operators.** -/
theorem IsScale.exists_pathSize_smul_le (hρ : IsScale e W ρ D c) {j p q : ℕ} (hp : j ≤ p)
    (hq : j ≤ q) (hpq : j + c ≤ p + q) {A : (Y → W) → Y → ℝ} (hA : IsSmoothing e A) :
    ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
      pathSize e ρ D j (fun t y => A (u t) y • w t y) ≤
        C * (pathSize e ρ D p u * pathSize e ρ D q w) := by
  induction j generalizing p q A with
  | zero => exact hρ.exists_smul_le A hA p q (by lia)
  | succ j ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hp)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hq)
    obtain ⟨C₀, h₀⟩ := hρ.exists_smul_le A hA (p + 1) (q + 1) (by lia)
    obtain ⟨C₁, h₁⟩ := ih (p := p + 1) (q := q) (by lia) (by lia) (by lia) hA
    choose! C₂ h₂ using fun i (hi : i ∈ D) => exists_pathSize_pathDeriv_smul_le_aux (j := j)
      (p := p) (q := q + 1) he hρ.some_mem
      (fun A p' hA hp' => ih (by lia) (by lia) (by lia) hA) hA hi
    refine ⟨C₀ + ∑ i ∈ D, 2 * (C₁ + C₂ i), fun u w hu hw => ?_⟩
    have hAu := hA.isSmoothFunctionFamily he hu
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (h₀ u w hu hw) (Finset.sum_le_sum fun i hi => ?_)
    rw [pathDeriv_smul hAu hw]
    refine (pathSize_add_le he j (hAu.smul (hw.pathDeriv he i))
      ((hAu.pathDeriv he i).smul hw)).trans ?_
    rw [mul_assoc, add_mul]
    gcongr
    · refine (h₁ u _ hu (hw.pathDeriv he i)).trans ?_
      gcongr
      exact pathSize_pathDeriv_le hi w
    · exact h₂ i hi u w hu hw

/-- Products with derivatives of smoothing operators. -/
theorem IsScale.exists_pathSize_pathDeriv_smul_le (hρ : IsScale e W ρ D c) {j p q : ℕ} (hp : j ≤ p)
    (hq : j ≤ q) (hpq : j + c ≤ p + q) {A : (Y → W) → Y → ℝ} (hA : IsSmoothing e A)
    {i : Option (Fin 3)} (hi : i ∈ D) :
    ∃ C : ℝ≥0, ∀ u w : ℝ → Y → W, IsSmoothFunctionFamily u → IsSmoothFunctionFamily w →
      pathSize e ρ D j (fun t y => pathDeriv e i (fun t => A (u t)) t y • w t y) ≤
        C * (pathSize e ρ D (p + 1) u * pathSize e ρ D q w) :=
  exists_pathSize_pathDeriv_smul_le_aux he hρ.some_mem
    (fun _ _ hA hp' => hρ.exists_pathSize_smul_le he (by lia) hq (by lia) hA) hA hi

end FurtherProofs.MonopoleKnot
