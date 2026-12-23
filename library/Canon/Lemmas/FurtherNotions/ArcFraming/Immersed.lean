/-
Rectangles that leave the boundary strictly inwards are immersed at their ends.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Strict

/-!
# Rectangles that leave the boundary strictly inwards are immersed at their ends

The differential of a rectangle at a point of an end which lies in the boundary is injective when
the velocity of the end line does not vanish and the rectangle leaves the boundary strictly inwards:
no vector pointing into the rectangle is mapped to a vector tangent to the boundary.

## Main results

* `FurtherNotions.TransverseEnds.LeavesInwards.injective_mfderivWithin`: the rectangle is immersed at
  its ends. -/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {m : ℕ} {a : Fin m → ℝ × ℝ → W}

/-- **Strictly inwards means immersed.**  Let the ends of the rectangles `a j`, which leave the
boundary strictly inwards, be regular curves in the boundary.  Then the rectangles are immersed at
the points of their ends. -/
theorem LeavesInwards.injective_mfderivWithin (ha : LeavesInwards I univ a)
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) bandRect) {j : Fin m} {q : ℝ × ℝ}
    (hq : q ∈ bandRect) (hq1 : q.1 = 0 ∨ q.1 = 1)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, a j (q.1, t) ∈ I.boundary W)
    (hreg : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q (0, 1) ≠ 0) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] E, D = mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q := ⟨_, rfl⟩
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q D :=
    hD ▸ ((hs j q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  rw [← hD] at hreg ⊢
  refine (injective_iff_map_eq_zero D).2 ?_
  rintro ⟨x, y⟩ hxy
  by_cases hx : x = 0
  · subst hx
    have h1 : y • D (0, 1) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
      exact hxy
    rw [(smul_eq_zero.1 h1).resolve_right hreg]
    rfl
  exfalso
  have hxp : 0 < |x| := abs_pos.2 hx
  -- a multiple of the vector which points into the rectangle
  set κ : ℝ := (2 * (|x| * (|x| + |y|)))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hx1 : |x| * |x| * κ ≤ 1 / 2 := by
    rw [hκ, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg y]
  have hy1 : |x| * |y| * κ ≤ 1 / 2 := by
    rw [hκ, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg y]
  set l : ℝ := (1 - 2 * q.1) * x * κ with hl
  have hlx : l * x = (1 - 2 * q.1) * (|x| * |x| * κ) := by
    rw [hl, abs_mul_abs_self]
    ring
  have hlx0 : 0 < |x| * |x| * κ := by positivity
  have hly : |l * y| ≤ 1 / 2 := by
    have h1 : |1 - 2 * q.1| = 1 := by rcases hq1 with h | h <;> rw [h] <;> norm_num
    rw [hl, abs_mul, abs_mul, abs_mul, h1, one_mul, abs_of_pos hκ0]
    linarith [show |x| * κ * |y| = |x| * |y| * κ by ring]
  set q' : ℝ × ℝ := (q.1 + l * x, l * y) with hq'
  have hq'm : q' ∈ bandRect := by
    refine ⟨?_, abs_le.1 (hly.trans (by norm_num))⟩
    show q.1 + l * x ∈ Icc (0 : ℝ) 1
    rw [hlx]
    rcases hq1 with h | h <;> rw [h] <;> constructor <;> linarith
  have hmaps : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * q.2 ∈ Icc (-1 : ℝ) 1 := fun u hu => abs_le.1 (by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact mul_le_one₀ (sub_le_self _ hu.1) (abs_nonneg _) (abs_le.2 hq.2))
  have hpath : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => ((q.1, (1 - u) * q.2) : ℝ × ℝ))
      (Icc 0 1) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, -q.2) : ℝ × ℝ)) := by
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * q.2) (-q.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const q.2
    have h2 := (hasDerivAt_const (0 : ℝ) q.1).prodMk h1
    exact h2.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  refine ha.velocity_ne hs (fun _ _ _ => mem_univ _) (fun _ _ _ _ => detectsBoundaryAt_univ _) j q
    hq hq1 q' hq'm (fun h => ?_) (fun u => a j (q.1, (1 - u) * q.2)) ?_ (fun u hu => ?_) (by simp)
    ?_
  · have h1 : l * x = 0 := add_eq_left.1 h
    rw [hlx] at h1
    rcases hq1 with h | h <;> rw [h] at h1 <;> linarith
  · exact (hs j).comp (contDiff_const.prodMk ((contDiff_const.sub contDiff_id).mul
      contDiff_const)).contMDiff.contMDiffOn fun u hu => ⟨hq.1, hmaps u hu⟩
  · rw [regionBoundary_univ_eq_boundary]
    exact hb _ (hmaps u hu)
  · have hq0 : ((q.1, (1 - (0 : ℝ)) * q.2) : ℝ × ℝ) = q := by rw [sub_zero, one_mul]
    have h1 := HasMFDerivWithinAt.comp (0 : ℝ) (g := a j) (g' := D)
      (f := fun u : ℝ => ((q.1, (1 - u) * q.2) : ℝ × ℝ)) (u := bandRect)
      (by rw [hq0]; exact hd) hpath fun u hu => ⟨hq.1, hmaps u hu⟩
    have h2 : D (q' - q) = D (0, -q.2) := by
      rw [show q' - q = l • (x, y) + (0, -q.2) by ext <;> simp [hq', sub_eq_add_neg], map_add,
        map_smul, hxy, smul_zero, zero_add]
    have h3 := h1.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one 0
      (left_mem_Icc.2 zero_le_one)).uniqueMDiffWithinAt)
    rw [← hD]
    refine (DFunLike.congr_fun h3 (1 : ℝ)).trans (Eq.trans ?_ h2.symm)
    show D ((1 : ℝ) • ((0, -q.2) : ℝ × ℝ)) = D (0, -q.2)
    rw [one_smul]

end FurtherNotions.TransverseEnds
