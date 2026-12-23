/-
Cutoffs supported near the boundary.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Cutoffs near the boundary

A neighbourhood of a compact set of boundary points carries cutoffs that are supported where `y` is
as small as desired, while `y` times their first derivatives stays bounded.

## Main results

* `FurtherNotions.NahmPole.exists_thin_cutoff`: these cutoffs.
-/

open Set Filter Topology Metric KapustinWitten
open scoped ContDiff

noncomputable section

namespace FurtherNotions.NahmPole

/-- **Cutoffs near the boundary**: `y` times the first derivatives has a bound that does not depend
on the width `η` of the support. -/
theorem exists_thin_cutoff {K O : Set Coord} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hK0 : ∀ z ∈ K, z 3 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → ∃ χ : Coord → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∩ {z | |z 3| < η} ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, χ z = 1) ∧
      ∀ z μ, |z 3| * ‖fderiv ℝ χ z (Pi.single μ 1)‖ ≤ B := by
  obtain ⟨χ₀, hχ₀, hc, hs, hI, V, hV, hKV, h1⟩ := DiracSystem.exists_cutoff hK hO hKO
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hB₀ : ∀ μ, ∃ B, ∀ z : Coord, ‖z 3 * fderiv ℝ χ₀ z (Pi.single μ 1)‖ ≤ B := fun μ =>
    ((continuous_apply 3).mul ((hχ₀.continuous_fderiv (by simp)).clm_apply
      continuous_const)).bounded_above_of_compact_support
        (((hc.fderiv_apply (𝕜 := ℝ) _).mul_left))
  choose B₀ hB₀ using hB₀
  obtain ⟨B₁, hB₁⟩ := (continuous_id.mul (f.contDiff.continuous_deriv
    (n := ∞) (by simp))).bounded_above_of_compact_support f.hasCompactSupport.deriv.mul_left
  refine ⟨∑ μ, |B₀ μ| + |B₁|, by positivity, fun η hη => ⟨fun z => χ₀ z * f (η⁻¹ * z 3),
    hχ₀.mul (f.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 3))), hc.mul_right,
    fun z hz => ⟨hs (tsupport_mul_subset_left hz), ?_⟩, fun z => ⟨mul_nonneg (hI z).1 f.nonneg,
      mul_le_one₀ (hI z).2 f.nonneg f.le_one⟩, ⟨V ∩ {z | |z 3| < η / 4}, ?_, ?_, ?_⟩, ?_⟩⟩
  · have hcl : IsClosed {w : Coord | |w 3| ≤ η / 2} :=
      isClosed_le (continuous_apply 3).abs continuous_const
    refine (closure_minimal (fun w hw => ?_) hcl hz).trans_lt (half_lt_self hη)
    have hw' : η⁻¹ * w 3 ∈ Function.support f := (mul_ne_zero_iff.1 hw).2
    rw [f.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hη),
      inv_mul_lt_iff₀ hη] at hw'
    exact hw'.le.trans_eq (by ring)
  · exact hV.inter (isOpen_lt (continuous_apply 3).abs continuous_const)
  · exact fun z hz => ⟨hKV hz, by simp [hK0 z hz, hη]⟩
  · rintro z ⟨hz, hz'⟩
    show χ₀ z * f (η⁻¹ * z 3) = 1
    rw [h1 z hz, one_mul]
    refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hη),
      inv_mul_le_iff₀ hη]
    exact (le_of_lt hz').trans_eq (by ring)
  · intro z μ
    have hd₀ : HasFDerivAt χ₀ (fderiv ℝ χ₀ z) z :=
      (hχ₀.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hf : HasDerivAt f (deriv f (η⁻¹ * z 3)) (η⁻¹ * z 3) :=
      (f.contDiff (n := ⊤)).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
    have hd := hd₀.mul (hf.comp_hasFDerivAt z
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).const_mul η⁻¹))
    rw [show fderiv ℝ (fun w : Coord => χ₀ w * f (η⁻¹ * w 3)) z = _ from hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply,
      ContinuousLinearMap.proj_apply]
    have h2 : |z 3| * ‖χ₀ z * (deriv f (η⁻¹ * z 3) * (η⁻¹ * (Pi.single μ 1 : Coord) 3))‖ ≤
        |B₁| := by
      have h3 : ‖(Pi.single μ 1 : Coord) 3‖ ≤ 1 :=
        (norm_le_pi_norm _ 3).trans_eq (by rw [Pi.norm_single, norm_one])
      have h4 : ‖χ₀ z‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (hI z).1]; exact (hI z).2
      calc _ = ‖χ₀ z‖ * ‖(Pi.single μ 1 : Coord) 3‖ * ‖η⁻¹ * z 3 * deriv f (η⁻¹ * z 3)‖ := by
            simp only [norm_mul, Real.norm_eq_abs]
            ring
        _ ≤ 1 * 1 * |B₁| := by
            gcongr
            exact (hB₁ _).trans (le_abs_self _)
        _ = _ := by ring
    have h5 : |z 3| * ‖f (η⁻¹ * z 3) * fderiv ℝ χ₀ z (Pi.single μ 1)‖ ≤ |B₀ μ| := by
      have h6 : ‖f (η⁻¹ * z 3)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg f.nonneg]; exact f.le_one
      calc _ = ‖f (η⁻¹ * z 3)‖ * ‖z 3 * fderiv ℝ χ₀ z (Pi.single μ 1)‖ := by
            simp only [norm_mul, Real.norm_eq_abs]
            ring
        _ ≤ 1 * |B₀ μ| := by
            gcongr
            exact (hB₀ μ z).trans (le_abs_self _)
        _ = _ := one_mul _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
    rw [mul_add]
    refine (add_le_add h2 h5).trans ((add_comm _ _).trans_le (add_le_add ?_ le_rfl))
    exact Finset.single_le_sum (f := fun μ => |B₀ μ|) (fun μ _ => abs_nonneg _) (Finset.mem_univ μ)

end FurtherNotions.NahmPole

end
