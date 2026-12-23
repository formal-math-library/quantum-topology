/-
Countably many smooth functions which separate the continuous functions of a real variable.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countably many bumps

A continuous function on an open set of real numbers is zero if its products with countably many
smooth functions of small support have the integral zero.

## Main definition

* `FurtherProofs.InstantonKnot.DeterminesOn β O`: the products with the functions `β j` determine
  the continuous functions.

## Main result

* `FurtherProofs.InstantonKnot.exists_seq_bump`: these functions.
-/

open scoped ContDiff Topology
open Set MeasureTheory Metric

namespace FurtherProofs.InstantonKnot

/-- The integrals of the products with the functions `β j` determine the continuous functions on
each open part of `O`. -/
def DeterminesOn (β : ℕ → ℝ → ℝ) (O : Set ℝ) : Prop :=
  ∀ U, IsOpen U → U ⊆ O → ∀ g : ℝ → ℝ, ContinuousOn g U →
    (∀ j, tsupport (β j) ⊆ U → ∫ t, β j t * g t = 0) → ∀ t ∈ U, g t = 0

/-- **Countably many smooth functions** with compact support in an open set `O` determine the
continuous functions on each open part of `O`. -/
theorem exists_seq_bump (O : Set ℝ) : ∃ β : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (β j)) ∧
    (∀ j, HasCompactSupport (β j)) ∧ (∀ j, tsupport (β j) ⊆ O) ∧ DeterminesOn β O := by
  have h1 (q : ℚ × ℚ) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ O ∧
      (0 < q.2 → closedBall (q.1 : ℝ) q.2 ⊆ O → tsupport b = closedBall (q.1 : ℝ) q.2 ∧
        (∀ t, 0 ≤ b t) ∧ ∀ t ∈ closedBall (q.1 : ℝ) (q.2 / 2), b t = 1) := by
    by_cases hq : 0 < q.2 ∧ closedBall (q.1 : ℝ) q.2 ⊆ O
    · have hq0 : (0 : ℝ) < q.2 := Rat.cast_pos.2 hq.1
      let χ : ContDiffBump (q.1 : ℝ) := ⟨q.2 / 2, q.2, half_pos hq0, half_lt_self hq0⟩
      exact ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq.trans_subset hq.2, fun _ _ =>
        ⟨χ.tsupport_eq, fun _ => χ.nonneg, fun t ht => χ.one_of_mem_closedBall ht⟩⟩
    · exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun h h' => (hq ⟨h, h'⟩).elim⟩
  choose b hb hbc hbO hb1 using h1
  obtain ⟨ν, hν⟩ := exists_surjective_nat (ℚ × ℚ)
  refine ⟨fun j => b (ν j), fun j => hb _, fun j => hbc _, fun j => hbO _,
    fun U hU hUO g hg h0 t ht => ?_⟩
  by_contra hgt
  have h2 : ∀ᶠ s in 𝓝 t, s ∈ U ∧ 0 < g t * g s := by
    refine .and (hU.mem_nhds ht) ?_
    exact (continuousAt_const.mul (hg.continuousAt (hU.mem_nhds ht))).eventually
      (lt_mem_nhds (mul_self_pos.2 hgt))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (show t - r / 2 < t + r / 2 by linarith)
  have h3 : |t - c| ≤ r / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : closedBall (c : ℝ) r ⊆ ball t ε := closedBall_subset_ball' (by
    rw [dist_comm, Real.dist_eq]
    linarith)
  obtain ⟨j, hj⟩ := hν (c, r)
  obtain ⟨h5, h6, h7⟩ := hb1 (c, r) (by exact_mod_cast hr0)
    (h4.trans fun s hs => hUO (hε' s hs).1)
  have h8 : tsupport (b (c, r)) ⊆ U := h5.trans_subset (h4.trans fun s hs => (hε' s hs).1)
  have h9 : ∫ s, b (c, r) s * g s = 0 := hj ▸ h0 j (show tsupport (b (ν j)) ⊆ U from hj ▸ h8)
  have h10 : tsupport (fun s => b (c, r) s * (g t * g s)) ⊆ tsupport (b (c, r)) :=
    tsupport_mul_subset_left
  have h11 : Continuous fun s => b (c, r) s * (g t * g s) :=
    ((hb (c, r)).continuous.continuousOn.mul
      (continuousOn_const.mul hg)).continuous_of_tsupport_subset hU (h10.trans h8)
  refine (h11.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := t)
    ((hbc (c, r)).mul_right) (fun s => ?_) ?_).ne' ?_
  · by_cases hs : s ∈ tsupport (b (c, r))
    · exact mul_nonneg (h6 s) (hε' s (h4 (h5 ▸ hs))).2.le
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
      exact le_rfl
  · rw [h7 t (by rwa [mem_closedBall, Real.dist_eq]), one_mul]
    exact (mul_self_pos.2 hgt).ne'
  · simp only [mul_left_comm _ (g t)]
    rw [integral_const_mul, h9, mul_zero]

end FurtherProofs.InstantonKnot
