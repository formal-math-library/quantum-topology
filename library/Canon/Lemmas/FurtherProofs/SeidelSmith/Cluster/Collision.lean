import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The blocks of the matrices when a third point joins a pair

A point at `-ε δ` moves to the pair `-η`, `η`, to `-ε η` in the end, while the point `-ε η` of the
pair moves to `0`.  The functions of the time `s` and of a number `α` between `-1` and `1` are the
entries of the matrices of a sphere over the segment between the two points of the pair.

## Main definitions

* `SeidelSmith.collisionEntry`, `SeidelSmith.collisionCorner`, `SeidelSmith.collisionBlock`
* `SeidelSmith.collisionWeight`: the factor of the metric.

## Main results

* `SeidelSmith.collisionWeight_mul_sq`: the equation of the blocks.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SeidelSmith

/-- The entry along the kernel, up to the sign `ε`. -/
def collisionEntry (ε η : ℝ) (x : ℝ × ℝ) : ℝ := -(x.1 * η / 2) - ε * ((2 - x.1) * η / 2 * x.2)

/-- The distance of this entry to the third point. -/
def collisionGap (ε δ η : ℝ) (x : ℝ × ℝ) : ℝ := δ * (1 - x.1) + x.1 * η - collisionEntry ε η x

/-- The entry along the image. -/
def collisionCorner (ε δ η : ℝ) (x : ℝ × ℝ) : ℝ :=
  collisionEntry ε η x ^ 2 - (1 - x.1) * η ^ 2 - (δ * (1 - x.1) + x.1 * η) * (x.1 * η)

/-- The factor of the metric, as a function of the time and of the entry along the kernel. -/
def collisionWeight (δ : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition x.1 + (1 - Real.smoothTransition x.1) / truncation (δ / 2) (δ - x.2)

/-- The factor of the mixed blocks. -/
def collisionBlock (ε δ η : ℝ) (x : ℝ × ℝ) : ℝ :=
  -(ε * ((2 - x.1) * η / 2 * √(truncation η (collisionGap ε δ η x) /
    collisionWeight δ (x.1, collisionEntry ε η x))))

theorem contDiff_collisionEntry (ε η : ℝ) : ContDiff ℝ ∞ (collisionEntry ε η) := by
  unfold collisionEntry
  fun_prop

theorem contDiff_collisionGap (ε δ η : ℝ) : ContDiff ℝ ∞ (collisionGap ε δ η) := by
  have := contDiff_collisionEntry ε η
  unfold collisionGap
  fun_prop

theorem contDiff_collisionCorner (ε δ η : ℝ) : ContDiff ℝ ∞ (collisionCorner ε δ η) := by
  have := contDiff_collisionEntry ε η
  unfold collisionCorner
  fun_prop

section Weight

variable {δ : ℝ} (hδ : 0 < δ)
include hδ

theorem collisionWeight_pos (x : ℝ × ℝ) : 0 < collisionWeight δ x := by
  have h1 := truncation_pos (half_pos hδ) (δ - x.2)
  have h2 := Real.smoothTransition.le_one x.1
  rcases (Real.smoothTransition.nonneg x.1).eq_or_lt with h | h
  · rw [collisionWeight, ← h]
    simpa using h1
  · exact add_pos_of_pos_of_nonneg h (div_nonneg (sub_nonneg.2 h2) h1.le)

theorem contDiff_collisionWeight : ContDiff ℝ ∞ (collisionWeight δ) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => truncation (δ / 2) (δ - x.2) :=
    (contDiff_truncation _).comp (contDiff_const.sub contDiff_snd)
  exact h1.add ((contDiff_const.sub h1).div h2 fun x => (truncation_pos (half_pos hδ) _).ne')

variable {ε η : ℝ} (hη : 0 < η)
include hη

theorem contDiff_collisionBlock : ContDiff ℝ ∞ (collisionBlock ε δ η) := by
  have h1 : ContDiff ℝ ∞ fun x => truncation η (collisionGap ε δ η x) :=
    (contDiff_truncation η).comp (contDiff_collisionGap ε δ η)
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => collisionWeight δ (x.1, collisionEntry ε η x) :=
    (contDiff_collisionWeight hδ).comp (contDiff_fst.prodMk (contDiff_collisionEntry ε η))
  have h3 := (h1.div h2 fun x => (collisionWeight_pos hδ _).ne').sqrt fun x =>
    (div_pos (truncation_pos hη _) (collisionWeight_pos hδ _)).ne'
  have h4 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (2 - x.1) * η / 2 := by fun_prop
  exact (contDiff_const.mul (h4.mul h3)).neg

theorem collisionBlock_ne_zero (hε : ε ≠ 0) {x : ℝ × ℝ} (hx : x.1 < 2) :
    collisionBlock ε δ η x ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero hε (mul_pos (half_pos (mul_pos (sub_pos.2 hx) hη))
    (Real.sqrt_pos.2 (div_pos (truncation_pos hη _) (collisionWeight_pos hδ _)))).ne')

end Weight

variable {ε δ η : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : 1 / 2 ≤ δ) (hη : 0 < η) (hη' : η ≤ 1 / 4)
  {x : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) (hx' : |x.2| ≤ 1)

include hε hδ hη hη' hx hx' in
/-- The third point stays away from the segment. -/
theorem le_collisionGap : η ≤ collisionGap ε δ η x := by
  have h1 : |ε * x.2| ≤ 1 := by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have h2 := (abs_le.1 h1).1
  rw [collisionGap, collisionEntry]
  have h3 : 0 ≤ (δ - 2 * η) * (1 - x.1) := mul_nonneg (by linarith) (by linarith [hx.2])
  have h4 : 0 ≤ (2 - x.1) * η / 2 * (ε * x.2 + 1) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith [hx.2]) hη.le) zero_le_two) (by linarith)
  nlinarith

include hε hδ hη hη' hx hx' in
/-- **The equation of the mixed blocks.** -/
theorem collisionWeight_mul_sq :
    collisionWeight δ (x.1, collisionEntry ε η x) * collisionBlock ε δ η x ^ 2 =
      ((2 - x.1) * η / 2) ^ 2 * collisionGap ε δ η x := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 := le_collisionGap hε hδ hη hη' hx hx'
  have h2 := collisionWeight_pos (by linarith : 0 < δ) (x.1, collisionEntry ε η x)
  rw [collisionBlock, truncation_of_le hη h1, neg_sq, mul_pow, mul_pow, hε2,
    Real.sq_sqrt (div_nonneg (hη.le.trans h1) h2.le)]
  field_simp

include hε hη hx hx' in
theorem abs_collisionEntry_le : |collisionEntry ε η x| ≤ η := by
  have h1 : |ε * x.2| ≤ 1 := by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have h2 := abs_le.1 h1
  have h3 : 0 ≤ (2 - x.1) * η / 2 :=
    div_nonneg (mul_nonneg (by linarith [hx.2]) hη.le) zero_le_two
  have h4 := mul_nonneg h3 (neg_le_iff_add_nonneg.1 h2.1)
  have h5 := mul_nonneg h3 (sub_nonneg.2 h2.2)
  have h6 := mul_nonneg hx.1 hη.le
  rw [collisionEntry, abs_le]
  constructor <;> nlinarith

include hε hδ hη hη' hx hx' in
/-- The factor of the metric in the beginning, and its bounds. -/
theorem collisionWeight_eq (hδ' : δ ≤ 1) :
    truncation (δ / 2) (δ - collisionEntry ε η x) = δ - collisionEntry ε η x ∧
      collisionWeight δ (x.1, collisionEntry ε η x) ∈ Icc (1 / 2 : ℝ) 4 := by
  have h1 := abs_le.1 (abs_collisionEntry_le hε hη hx hx')
  have h2 : truncation (δ / 2) (δ - collisionEntry ε η x) = δ - collisionEntry ε η x :=
    truncation_of_le (by linarith) (by linarith)
  refine ⟨h2, ?_⟩
  have h3 := Real.smoothTransition.nonneg x.1
  have h4 := Real.smoothTransition.le_one x.1
  have h5 : 1 / 4 ≤ δ - collisionEntry ε η x := by linarith
  have h6 : δ - collisionEntry ε η x ≤ 2 := by linarith
  have h7 : (δ - collisionEntry ε η x)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h8 : 1 / 2 ≤ (δ - collisionEntry ε η x)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  simp only [collisionWeight, h2, div_eq_mul_inv _ (δ - collisionEntry ε η x)]
  constructor <;> nlinarith

include hε hδ hη hη' hx hx' in
/-- The blocks tend to zero with the pair. -/
theorem abs_collision_le (hδ' : δ ≤ 1) : |collisionCorner ε δ η x| ≤ 4 * η ∧
    |collisionBlock ε δ η x| ≤ 4 * η ∧
    |collisionWeight δ (x.1, collisionEntry ε η x) * collisionBlock ε δ η x| ≤ 4 * η := by
  have h1 := abs_collisionEntry_le hε hη hx hx'
  obtain ⟨-, h2, h3⟩ := collisionWeight_eq hε hδ hη hη' hx hx' hδ'
  have h4 := collisionWeight_mul_sq hε hδ hη hη' hx hx'
  have h5 : collisionGap ε δ η x ≤ 2 := by
    have h5 := (abs_le.1 h1).1
    have h6 := mul_nonneg (by linarith : 0 ≤ δ) hx.1
    have h7 := mul_nonneg hη.le (sub_nonneg.2 hx.2)
    rw [collisionGap]
    nlinarith
  have h6 := hη.le.trans (le_collisionGap hε hδ hη hη' hx hx')
  have h7 : ((2 - x.1) * η / 2) ^ 2 ≤ η ^ 2 := by
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith [hx.2]) hη.le) zero_le_two) ?_ 2
    have h7 := mul_nonneg hx.1 hη.le
    linarith
  have h8 : ((2 - x.1) * η / 2) ^ 2 * collisionGap ε δ η x ≤ η ^ 2 * 2 :=
    mul_le_mul h7 h5 h6 (sq_nonneg η)
  refine ⟨?_, abs_le_of_sq_le_sq ?_ (by linarith), abs_le_of_sq_le_sq ?_ (by linarith)⟩
  · have h9 := sq_abs (collisionEntry ε η x) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h10 := sq_nonneg (collisionEntry ε η x)
    have h11 : 0 ≤ δ * (1 - x.1) + x.1 * η := add_nonneg
      (mul_nonneg (by linarith) (by linarith [hx.2])) (mul_nonneg hx.1 hη.le)
    have h12 : δ * (1 - x.1) + x.1 * η ≤ 1 := by nlinarith [hx.1, hx.2]
    have h13 := mul_nonneg hx.1 hη.le
    have h14 : x.1 * η ≤ η := by nlinarith [hx.2]
    have h15 := mul_nonneg h11 h13
    have h16 : (δ * (1 - x.1) + x.1 * η) * (x.1 * η) ≤ η := by nlinarith
    have h17 : 0 ≤ (1 - x.1) * η ^ 2 := mul_nonneg (by linarith [hx.2]) (sq_nonneg η)
    have h18 : (1 - x.1) * η ^ 2 ≤ η := by nlinarith [hx.1, hx.2]
    rw [collisionCorner, abs_le]
    constructor <;> nlinarith
  · nlinarith [sq_nonneg (collisionBlock ε δ η x)]
  · nlinarith [sq_nonneg (collisionBlock ε δ η x)]

end SeidelSmith
