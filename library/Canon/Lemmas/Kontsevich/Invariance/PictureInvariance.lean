/-
The integral of a family of pictures of Morse knots: constant while the critical levels are
pairwise different, continuous always.
-/
import Canon.Lemmas.Kontsevich.Invariance.Lam
import Canon.Lemmas.Kontsevich.Invariance.Rate
import Canon.Lemmas.Kontsevich.Invariance.TruncRegular
import Canon.Lemmas.Kontsevich.Invariance.WordContinuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The integral along a family of pictures of Morse knots

The part of degree `m` of the integral of the pictures of a family of Morse knots is compared
with the same part for the family cut off near the critical points.  The two differ by a power
of the size of the cut, uniformly over compact intervals of times; the cut-off families are
regular, so that their integrals are continuous in the time, and they change by a power of the
size of the cut while the critical levels are pairwise different.  Hence:

* `PictureFamily.IsMorseLikeOn.term_eq_of_isStrictAt`: the integral does not change while the
  critical levels are pairwise different;
* `PictureFamily.IsMorseLikeOn.continuousOn_term`: the integral is continuous in the time.
-/

open scoped Topology
open ChordDiagram Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A constant times the fourth root of `η` tends to `0` as `η` decreases to `0`. -/
theorem tendsto_mul_rpow_quarter (C : ℝ) :
    Tendsto (fun η : ℝ => C * η ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0).const_mul C
  rw [Real.zero_rpow (by norm_num), mul_zero] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-- The value of a linear functional on the part of degree `m` of the integral of the pictures
of a family is continuous in the parameter wherever the integrals of all words are. -/
theorem PictureFamily.continuousOn_term_of_wordIntegral (Q : PictureFamily) {U : Set ℝ} (m : ℕ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    (hc : ∀ w : Fin m → Fin Q.c × Fin Q.c,
      ContinuousOn (fun ξ => (Q.pic ξ).wordIntegral w) U) :
    ContinuousOn (fun ξ => ℓ ((Q.pic ξ).term m)) U := by
  have key : (fun ξ => ℓ ((Q.pic ξ).term m)) = fun ξ =>
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin Q.c × Fin Q.c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign Q.up w : ℤ) : ℂ) * (Q.pic ξ).wordIntegral w) *
            ℓ (ReducedSpace.of ℂ (wordDiagram Q.up w))
        else 0 := by
    funext ξ
    change ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      ∑ w : Fin m → Fin Q.c × Fin Q.c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign Q.up w : ℤ) : ℂ) * (Q.pic ξ).wordIntegral w) •
            ReducedSpace.of ℂ (wordDiagram Q.up w)
        else 0) = _
    rw [map_smul, map_sum, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
    split_ifs
    · rw [map_smul, smul_eq_mul]
    · rw [map_zero]
  rw [key]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun w _ => ?_)
  split_ifs
  · exact (continuousOn_const.mul (hc w)).mul continuousOn_const
  · exact continuousOn_const

/-- While the critical levels are pairwise different, the integral of a family of pictures
of Morse knots does not change. -/
theorem PictureFamily.IsMorseLikeOn.term_eq_of_isStrictAt {F : PictureFamily} {Λ : Set ℝ}
    (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hab : a ≤ b) (hΛab : Icc a b ⊆ Λ)
    (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) (m : ℕ) : (F.pic a).term m = (F.pic b).term m := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨C₁, η₁, hη₁, hrate⟩ := h.exists_rate hΛ hΛab m ℓ
  obtain ⟨C₂, η₂, hη₂, hlam⟩ := h.exists_lam hΛ hab hΛab hs m ℓ
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖ℓ ((F.pic a).term m - (F.pic b).term m)‖ ≤
      (C₁ + C₂ + C₁) * η ^ (1 / 4 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hη₁ hη₂)] with η hη
    have h1 := hrate a (left_mem_Icc.2 hab) η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
    have h2 := hrate b (right_mem_Icc.2 hab) η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
    have h3 := hlam η ⟨hη.1, hη.2.trans_le (min_le_right _ _)⟩
    rw [norm_sub_rev] at h2 h3
    have e : ℓ ((F.pic a).term m - (F.pic b).term m) =
        (ℓ ((F.pic a).term m) - ℓ (((F.trunc η).pic a).term m)) +
          (ℓ (((F.trunc η).pic a).term m) - ℓ (((F.trunc η).pic b).term m)) +
          (ℓ (((F.trunc η).pic b).term m) - ℓ ((F.pic b).term m)) := by
      rw [map_sub]
      ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    linarith
  exact norm_le_zero_iff.1 (ge_of_tendsto (tendsto_mul_rpow_quarter _) hev)

/-- The integral of a family of pictures of Morse knots is continuous in the time,
also at the times at which two critical points are on one level. -/
theorem PictureFamily.IsMorseLikeOn.continuousOn_term {F : PictureFamily} {Λ : Set ℝ}
    (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    ContinuousOn (fun u => ℓ ((F.pic u).term m)) Λ := by
  intro u₀ hu₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΛ u₀ hu₀
  have hab : u₀ - ε / 2 ≤ u₀ + ε / 2 := by linarith
  have hΛab : Icc (u₀ - ε / 2) (u₀ + ε / 2) ⊆ Λ := fun x hx =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨C, η₁, hη₁, hrate⟩ := h.exists_rate hΛ hΛab m ℓ
  obtain ⟨η₂, a', b', hη₂, ha', hb', -, hreg⟩ := h.exists_isRegularOn_trunc hΛ hab hΛab
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun s hs => ?_
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨η, hη, hηδ⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min hη₁ hη₂))).and
    ((tendsto_mul_rpow_quarter C).eventually (gt_mem_nhds hδ))).exists
  have hη₁' : η ∈ Ioo 0 η₁ := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hη₂' : η ∈ Ioo 0 η₂ := ⟨hη.1, hη.2.trans_le (min_le_right _ _)⟩
  refine ⟨Ioo (u₀ - ε / 2) (u₀ + ε / 2), Ioo_mem_nhds (by linarith) (by linarith),
    fun u => ℓ (((F.trunc η).pic u).term m), ?_, fun y hy => hδs ?_⟩
  · exact ((F.trunc η).continuousOn_term_of_wordIntegral m ℓ fun w =>
      (hreg η hη₂').continuousOn_wordIntegral isOpen_Ioo w).continuousAt
        (Ioo_mem_nhds (by linarith) (by linarith))
  · rw [dist_eq_norm]
    exact (hrate y (Ioo_subset_Icc_self hy) η hη₁').trans_lt hηδ

end Invariance

end Kontsevich

end
