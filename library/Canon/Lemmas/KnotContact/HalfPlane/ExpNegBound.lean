/-
Functions of `exp (-w)` decay exponentially at the right end of a strip.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Functions of `exp (-w)`

A function that is smooth near zero and zero there, composed with `exp (-w)`, decays exponentially
with all derivatives where the real part of `w` is large.
-/

noncomputable section

namespace KnotContact

open Set Metric
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All derivatives of `exp (-w)` have the norm of its value at most. -/
theorem norm_iteratedFDeriv_exp_neg (n : ℕ) (w : ℂ) :
    ‖iteratedFDeriv ℝ n (fun v : ℂ => Complex.exp (-v)) w‖ ≤ Real.exp (-w.re) := by
  have h : ContDiff ℂ n fun v : ℂ => Complex.exp (-v) := Complex.contDiff_exp.comp contDiff_neg
  rw [← (h.contDiffAt (x := w)).restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_neg, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, norm_smul]
  simp [Complex.norm_exp]

/-- A function that is smooth near zero and zero there gives an exponentially decaying function of
`exp (-w)` at the right end of a strip, or of another set `S`. -/
theorem exists_bound_comp_exp_neg {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {G : ℂ → F} {W : Set ℂ}
    {r : ℝ} (hW : IsOpen W) (hr : 0 < r) (hB : closedBall (0 : ℂ) r ⊆ W) (hG : ContDiffOn ℝ ∞ G W)
    (hG0 : G 0 = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ w ∈ S, max 0 (-Real.log r) < w.re →
      ‖iteratedFDerivWithin ℝ n (fun v => G (Complex.exp (-v))) S w‖ ≤ C * Real.exp (-w.re) := by
  set R : ℝ := max 0 (-Real.log r)
  set s : Set ℂ := S ∩ {v | R < v.re}
  have hU : IsOpen {v : ℂ | R < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs : UniqueDiffOn ℝ s := hS.inter hU
  have hm : ∀ v ∈ s, Complex.exp (-v) ∈ closedBall (0 : ℂ) r := fun v hv => by
    have h : -v.re ≤ Real.log r := by
      have := le_max_right (0 : ℝ) (-Real.log r)
      linarith [show R < v.re from hv.2]
    simpa [Complex.norm_exp, Real.exp_log hr] using Real.exp_le_exp.2 h
  have hψC : ContDiff ℂ ∞ fun v : ℂ => Complex.exp (-v) := Complex.contDiff_exp.comp contDiff_neg
  have hψ : ContDiff ℝ ∞ fun v : ℂ => Complex.exp (-v) := hψC.restrict_scalars ℝ
  have hb : ∀ i : ℕ, ∃ M, ∀ y ∈ closedBall (0 : ℂ) r, ‖iteratedFDerivWithin ℝ i G W y‖ ≤ M :=
    fun i => (isCompact_closedBall 0 r).exists_bound_of_continuousOn
      ((hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hW.uniqueDiffOn).mono hB)
  choose M hM using hb
  set N : ℝ := ∑ i ∈ Finset.range (n + 2), |M i|
  have hN : ∀ i ≤ n + 1, ∀ y ∈ closedBall (0 : ℂ) r, ‖iteratedFDerivWithin ℝ i G W y‖ ≤ N :=
    fun i hi y hy => (hM i y hy).trans ((le_abs_self _).trans (Finset.single_le_sum
      (fun j _ => abs_nonneg (M j)) (Finset.mem_range.2 (by omega))))
  refine ⟨n.factorial * N, fun w hw hR => ?_⟩
  have hws : w ∈ s := ⟨hw, hR⟩
  rw [← iteratedFDerivWithin_inter_open hU (show w ∈ {v : ℂ | R < v.re} from hR)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
    have h1 := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      (f := G) (C := N)
      (fun y hy => (hG.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hB hy)))
      (fun y hy => by
        rw [← fderivWithin_of_isOpen hW (hB hy),
          ← norm_iteratedFDerivWithin_one _ (hW.uniqueDiffOn _ (hB hy))]
        exact hN 1 le_rfl y hy) hz (hm w hws)
    rw [hG0, sub_zero, sub_zero, Complex.norm_exp, Complex.neg_re] at h1
    simpa [norm_iteratedFDerivWithin_zero] using h1
  · set D : ℝ := Real.exp (-w.re / n)
    have hre : 0 ≤ w.re := (le_max_left _ _).trans hR.le
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDerivWithin ℝ i (fun v : ℂ => Complex.exp (-v)) s w‖ ≤ D ^ i := fun i _ hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
        (hψ.contDiffAt.of_le (by exact_mod_cast le_top)) hws, ← Real.exp_nat_mul]
      refine (norm_iteratedFDeriv_exp_neg i w).trans (Real.exp_le_exp.2 ?_)
      have hi' : (i : ℝ) / n ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hn)]
        exact_mod_cast hi
      rw [show (i : ℝ) * (-w.re / n) = -(w.re * (i / n)) by ring]
      nlinarith
    refine (norm_iteratedFDerivWithin_comp_le hG hψ.contDiffOn (by exact_mod_cast le_top)
      hW.uniqueDiffOn hs (fun v hv => hB (hm v hv)) hws
      (fun i hi => hN i (by omega) _ (hm w hws)) hD).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

end KnotContact

end
