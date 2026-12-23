/-
A planar surface is path connected.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.Goldman.Loops.FreeClass
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connectedness of planar surfaces

The plane without the centres of the holes retracts onto the surface: points outside the disc go
radially to the outer circle and points inside a hole radially to its circle.  So the surface is
path connected and every free class comes from a based loop.

## Main results

* `GoldmanTuraev.PlanarSurface.isPathConnected_carrier`
* `GoldmanTuraev.PlanarSurface.classOf_surjective`
-/

open Metric Set

noncomputable section

namespace GoldmanTuraev.PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- A planar surface is path connected. -/
theorem isPathConnected_carrier : IsPathConnected P.carrier := by
  classical
  set C := P.centre
  set R := P.radius
  set c := P.holeCentre
  set r := P.holeRadius
  let clamp := fun y : EuclideanSpace ℝ (Fin 2) => C + (R / max R ‖y - C‖) • (y - C)
  let push := fun y : EuclideanSpace ℝ (Fin 2) =>
    y + ∑ i, max 0 (r i / ‖y - c i‖ - 1) • (y - c i)
  have hR : ∀ y, (0 : ℝ) < max R ‖y - C‖ := fun y => P.radius_pos.trans_le (le_max_left _ _)
  have hcb : ∀ i, c i ∈ ball C R := fun i =>
    P.subset_ball i (mem_closedBall_self (P.holeRadius_pos i).le)
  have hclamp : ∀ y ∈ (range c)ᶜ, clamp y ∈ closedBall C R \ range c := by
    intro y hy
    rcases le_or_gt ‖y - C‖ R with h | h
    · have e : clamp y = y := by
        simp only [clamp]
        rw [max_eq_left h, div_self P.radius_pos.ne', one_smul, add_sub_cancel]
      exact e.symm ▸ ⟨mem_closedBall_iff_norm.2 h, hy⟩
    · have e : ‖clamp y - C‖ = R := by
        simp only [clamp]
        rw [add_sub_cancel_left, norm_smul, max_eq_right h.le, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg P.radius_pos.le (norm_nonneg _)),
          div_mul_cancel₀ _ (P.radius_pos.trans h).ne']
      refine ⟨mem_closedBall_iff_norm.2 e.le, ?_⟩
      rintro ⟨i, hi⟩
      exact (mem_ball_iff_norm.1 (hi ▸ hcb i)).ne e
  have hfix : ∀ i y, r i ≤ ‖y - c i‖ → max 0 (r i / ‖y - c i‖ - 1) • (y - c i) = 0 := by
    intro i y h
    rw [max_eq_left, zero_smul]
    rw [sub_nonpos, div_le_one ((P.holeRadius_pos i).trans_le h)]
    exact h
  have hpush : ∀ y ∈ closedBall C R \ range c, push y ∈ P.carrier := by
    rintro y ⟨hy, hyc⟩
    by_cases h : ∃ i, ‖y - c i‖ < r i
    · obtain ⟨i, hi⟩ := h
      have hd : 0 < ‖y - c i‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun e => hyc ⟨i, e.symm⟩)
      have hj : ∀ j, j ≠ i → r j ≤ ‖y - c j‖ := fun j hji => le_of_not_gt fun hlt =>
        disjoint_left.1 (P.disjoint hji) (mem_closedBall_iff_norm.2 hlt.le)
          (mem_closedBall_iff_norm.2 hi.le)
      have e : push y = c i + (r i / ‖y - c i‖) • (y - c i) := by
        simp only [push]
        rw [Finset.sum_eq_single i (fun j _ hji => hfix j y (hj j hji))
          (fun h => absurd (Finset.mem_univ i) h), max_eq_right, sub_smul, one_smul]
        · abel
        · rw [sub_nonneg, one_le_div hd]
          exact hi.le
      have hn : ‖push y - c i‖ = r i := by
        rw [e, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (P.holeRadius_pos i).le hd.le), div_mul_cancel₀ _ hd.ne']
      have hmem : push y ∈ closedBall (c i) (r i) := mem_closedBall_iff_norm.2 hn.le
      refine ⟨ball_subset_closedBall (P.subset_ball i hmem), fun h => ?_⟩
      obtain ⟨j, hj'⟩ := mem_iUnion.1 h
      rcases eq_or_ne i j with rfl | hij
      · exact (mem_ball_iff_norm.1 hj').ne hn
      · exact disjoint_left.1 (P.disjoint hij) hmem (ball_subset_closedBall hj')
    · push Not at h
      have e : push y = y := by simp only [push]; simp [hfix _ _ (h _)]
      refine ⟨by rwa [e], fun hu => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [e] at hi
      exact (h i).not_gt (mem_ball_iff_norm.1 hi)
  have hmem : ∀ x ∈ P.carrier, x ∈ (range c)ᶜ ∧ push (clamp x) = x := by
    rintro x ⟨hx, hxh⟩
    have hxi : ∀ i, r i ≤ ‖x - c i‖ := fun i =>
      not_lt.1 fun h => hxh (mem_iUnion.2 ⟨i, mem_ball_iff_norm.2 h⟩)
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact hxh (mem_iUnion.2 ⟨i, mem_ball_self (P.holeRadius_pos i)⟩)
    · have e : clamp x = x := by
        simp only [clamp]
        rw [max_eq_left (mem_closedBall_iff_norm.1 hx), div_self P.radius_pos.ne', one_smul,
          add_sub_cancel]
      rw [e]
      simp only [push]
      simp [hfix _ _ (hxi _)]
  have himage : P.carrier = (fun y => push (clamp y)) '' (range c)ᶜ :=
    Subset.antisymm (fun x hx => ⟨x, (hmem x hx).1, (hmem x hx).2⟩)
      (image_subset_iff.2 fun y hy => hpush _ (hclamp y hy))
  have hcl : Continuous clamp := continuous_const.add ((continuous_const.div
    (continuous_const.max (by fun_prop)) fun y => (hR y).ne').smul (by fun_prop))
  have hpu : ContinuousOn push (closedBall C R \ range c) := by
    refine continuousOn_id.add (continuousOn_finsetSum _ fun i _ => ?_)
    have hd : ContinuousOn (fun y => r i / ‖y - c i‖ - 1) (closedBall C R \ range c) :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const).norm fun y hy =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => hy.2 ⟨i, e.symm⟩)).sub continuousOn_const
    exact (continuousOn_const.sup hd).smul (continuousOn_id.sub continuousOn_const)
  rw [himage]
  exact ((finite_range c).countable.isPathConnected_compl_of_one_lt_rank 
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)).image'
    (hpu.comp hcl.continuousOn hclamp)

/-- Every free class of a planar surface comes from a loop at the base point. -/
theorem classOf_surjective : Function.Surjective P.classOf := by
  intro x
  obtain ⟨p, a, rfl⟩ := Goldman.exists_freeClassOf_eq x
  have : PathConnectedSpace P.carrier :=
    isPathConnected_iff_pathConnectedSpace.1 P.isPathConnected_carrier
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath P.basePoint p)
  exact ⟨MulOpposite.op (FundamentalGroup.fromPath ((q.trans a).trans q.symm)),
    Goldman.freeClassOf_conj q a⟩

end GoldmanTuraev.PlanarSurface

end
