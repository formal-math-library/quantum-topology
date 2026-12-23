/-
Derivatives of functions of temperate growth and of square roots, along other functions.
-/
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polynomial bounds of derivatives

If a number bounds the derivatives of a function at a point, then a power of it bounds those of the
composition with a function of temperate growth.  The same holds for the square root if the number
bounds the inverse of the function as well.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_iteratedFDeriv_temperate_le`.
* `FurtherProofs.InstantonKnot.exists_norm_iteratedFDeriv_sqrt_le`.
-/

open scoped ContDiff NNReal
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivatives of a function of temperate growth, along another function. -/
theorem exists_norm_iteratedFDeriv_temperate_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : W → Z} (hf : f.HasTemperateGrowth) (m : ℕ) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ (u : X → W), ContDiff ℝ ∞ u → ∀ (x : X) (s : ℝ≥0), 1 ≤ s →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u x‖ ≤ s) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun x => f (u x)) x‖ ≤ C * s ^ n := by
  obtain ⟨k, C, hC0, hC⟩ := hf.norm_iteratedFDeriv_le_uniform m
  lift C to ℝ≥0 using hC0
  refine ⟨m.factorial * (C * 2 ^ k), k + m, fun u hu x s hs hus i hi => ?_⟩
  have hs' : (1 : ℝ) ≤ s := hs
  have h0 : ‖u x‖ ≤ s := norm_iteratedFDeriv_zero.symm.trans_le (hus 0 (Nat.zero_le m))
  have h1 (l : ℕ) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l f (u x)‖ ≤ C * (2 * s) ^ k :=
    (hC l (hl.trans hi) (u x)).trans (by gcongr; linarith)
  refine (norm_iteratedFDeriv_comp_le hf.1 hu (mod_cast le_top) x h1 (D := s) fun l hl hli =>
    (hus l (hli.trans hi)).trans (le_self_pow₀ hs' (Nat.one_le_iff_ne_zero.1 hl))).trans ?_
  have h2 : (i.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hi
  calc (i.factorial : ℝ) * (C * (2 * s) ^ k) * s ^ i ≤ m.factorial * (C * (2 * s) ^ k) * s ^ m := by
        gcongr
    _ = _ := by push_cast; ring

/-- The derivatives of a square root. -/
theorem exists_norm_iteratedFDeriv_sqrt_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (f : X → ℝ), ContDiff ℝ ∞ f →
    ∀ (x : X) (s : ℝ≥0), 1 ≤ s → 1 ≤ s * f x → (∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ s) →
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun x => √(f x)) x‖ ≤ C * s ^ (2 * m + 1) := by
  have hg : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun t ht =>
    (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) 1‖₊ ≤ K :=
    ⟨∑ i ∈ Finset.range (m + 1), ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) 1‖₊, fun i hi =>
      Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) 1‖₊)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  refine ⟨m.factorial * K, fun f hf x s hs h1 hfs i hi => ?_⟩
  have hs' : (1 : ℝ) ≤ s := hs
  have h0 : 0 < f x := pos_of_mul_pos_right (one_pos.trans_le h1) s.coe_nonneg
  have h0' : (f x)⁻¹ ≤ s := by rwa [inv_le_iff_one_le_mul₀ h0]
  set g : X → ℝ := (f x)⁻¹ • f with hgdef
  have hgc : ContDiff ℝ ∞ g := hf.const_smul (f x)⁻¹
  have hgx : g x = 1 := inv_mul_cancel₀ h0.ne'
  have hgs : IsOpen {y | 0 < g y} := isOpen_lt continuous_const hgc.continuous
  have hx : x ∈ {y | 0 < g y} := by simp [hgx]
  have h2 (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l g x‖ ≤ (s : ℝ) ^ 2 := by
    rw [hgdef, iteratedFDeriv_const_smul_apply (hf.of_le (mod_cast le_top)).contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h0.le), sq]
    exact mul_le_mul h0' (hfs l hl) (norm_nonneg _) s.coe_nonneg
  have h3 := norm_iteratedFDerivWithin_comp_le (x := x) (n := i) (N := ∞) hg hgc.contDiffOn
    (mod_cast le_top) isOpen_Ioi.uniqueDiffOn hgs.uniqueDiffOn (fun y hy => hy) hx
    (C := K) (D := (s : ℝ) ^ 2) (fun l hl => ?_) fun l hl hli => ?_
  · have h4 : (fun x => √(f x)) = √(f x) • (Real.sqrt ∘ g) := funext fun y => by
      rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← Real.sqrt_mul h0.le, hgdef,
        Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0.ne']
    have h5 : ContDiffAt ℝ i (Real.sqrt ∘ g) x :=
      ((Real.contDiffAt_sqrt (by simp [hgx])).comp x hgc.contDiffAt).of_le (mod_cast le_top)
    have h6 : √(f x) ≤ s := by
      refine (Real.sqrt_le_iff.2 ⟨s.coe_nonneg, ?_⟩)
      exact ((le_abs_self _).trans (norm_iteratedFDeriv_zero.symm.trans_le
        (hfs 0 (Nat.zero_le m)))).trans (le_self_pow₀ hs' two_ne_zero)
    rw [h4, iteratedFDeriv_const_smul_apply h5, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← iteratedFDerivWithin_of_isOpen i hgs hx]
    refine (mul_le_mul h6 h3 (norm_nonneg _) s.coe_nonneg).trans ?_
    calc (s : ℝ) * (i.factorial * K * (s ^ 2) ^ i) ≤ s * (m.factorial * K * (s ^ 2) ^ m) := by
          gcongr
          exact one_le_pow₀ hs'
      _ = _ := by push_cast; ring
  · rw [hgx]
    exact hK l (hl.trans hi)
  · rw [iteratedFDerivWithin_of_isOpen l hgs hx]
    exact (h2 l (hli.trans hi)).trans (le_self_pow₀ (one_le_pow₀ hs')
      (Nat.one_le_iff_ne_zero.1 hl))

end FurtherProofs.InstantonKnot
