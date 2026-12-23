/-
Lines which come out of a point and become vertical.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlotLines

/-!
# Lines which come out of a point and become vertical

The lines `rayPos` come out of the highest point of the disc.  They are straight at first and
vertical from some height on, they are ordered from the left to the right, and they leave the disc
downwards.

## Main results

* `FurtherProofs.KuperbergHennings.strictMono_rayPos`, `surjective_rayPos`: at each height below
  the highest point the lines fill the horizontal line.
* `FurtherProofs.KuperbergHennings.exists_hasDerivAt_rayPos_height`: they leave the disc
  transversally.
-/

open scoped ContDiff Topology
open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The height at which the line with the label `l` turns. -/
private def turnHeight (l : ℝ) : ℝ :=
  2 / 5 * (19 / 20 - l ^ 2)

private theorem rayTurn_mk (l y : ℝ) :
    rayTurn (l, y) = y + ramp (50 * (turnHeight l - y)) / 50 :=
  rfl

private theorem rayPos_mk (l y : ℝ) : rayPos (l, y) = l * (1 - rayTurn (l, y)) :=
  rfl

private theorem le_rayTurn (l y : ℝ) : y ≤ rayTurn (l, y) := by
  have := ramp_nonneg (50 * (turnHeight l - y))
  rw [rayTurn_mk]
  linarith

private theorem rayTurn_of_le {l y : ℝ} (h : turnHeight l ≤ y) : rayTurn (l, y) = y := by
  rw [rayTurn_mk, ramp_of_nonpos (by linarith), zero_div, add_zero]

private theorem rayTurn_le {l y : ℝ} (h : y ≤ turnHeight l) : rayTurn (l, y) ≤ turnHeight l := by
  have := ramp_le (show 0 ≤ 50 * (turnHeight l - y) by linarith)
  rw [rayTurn_mk]
  linarith

private theorem sub_le_rayTurn (l y : ℝ) : turnHeight l - 1 / 50 ≤ rayTurn (l, y) := by
  have := sub_one_le_ramp (50 * (turnHeight l - y))
  rw [rayTurn_mk]
  linarith

private theorem turnHeight_le (l : ℝ) : turnHeight l ≤ 19 / 50 := by
  rw [turnHeight]
  nlinarith [sq_nonneg l]

private theorem rayTurn_le_max (l y : ℝ) : rayTurn (l, y) ≤ max y (turnHeight l) := by
  rcases le_total y (turnHeight l) with h | h
  · exact (rayTurn_le h).trans (le_max_right _ _)
  · exact (rayTurn_of_le h).trans_le (le_max_left _ _)

private theorem rayTurn_lt_one {l y : ℝ} (hy : y < 1) : rayTurn (l, y) < 1 :=
  (rayTurn_le_max l y).trans_lt (max_lt hy ((turnHeight_le l).trans_lt (by norm_num)))

theorem contDiff_rayPos : ContDiff ℝ ∞ rayPos := by
  have h : ContDiff ℝ ∞ rayTurn := contDiff_snd.add ((contDiff_ramp.comp (contDiff_const.mul
    ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.pow 2))).sub contDiff_snd))).div_const _)
  exact contDiff_fst.mul (contDiff_const.sub h)

/-- The lines are ordered from the left to the right. -/
theorem exists_hasDerivAt_rayPos {l y : ℝ} (hy : y < 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun l => rayPos (l, y)) d l := by
  set T := smoothTransition (50 * (turnHeight l - y)) with hT
  have h1 : HasDerivAt (fun l => rayTurn (l, y)) (-(4 / 5 * l * T)) l := by
    have h2 : HasDerivAt (fun l => 50 * (turnHeight l - y)) (-(40 * l)) l := by
      have h3 := (((hasDerivAt_pow 2 l).const_sub (19 / 20)).const_mul (2 / 5)).sub_const y
      exact (h3.const_mul 50).congr_deriv (by norm_num; ring)
    have h3 := (((hasDerivAt_ramp _).comp l h2).div_const 50).const_add y
    exact h3.congr_deriv (by rw [← hT]; ring)
  refine ⟨1 - rayTurn (l, y) + 4 / 5 * l ^ 2 * T, ?_, ?_⟩
  · have h2 : 0 ≤ T := smoothTransition.nonneg _
    have h3 := rayTurn_lt_one (l := l) hy
    positivity
  · exact ((hasDerivAt_id' l).mul (h1.const_sub 1)).congr_deriv (by ring)

theorem strictMono_rayPos {y : ℝ} (hy : y < 1) : StrictMono fun l => rayPos (l, y) :=
  strictMono_of_deriv_pos fun l => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_rayPos (l := l) hy
    rwa [h.deriv]

/-- At each height the lines fill the horizontal line. -/
theorem surjective_rayPos {y : ℝ} (hy : y < 1) : Function.Surjective fun l => rayPos (l, y) := by
  have hc : Continuous fun l => rayPos (l, y) :=
    contDiff_rayPos.continuous.comp (continuous_id.prodMk continuous_const)
  have hm : 0 < 1 - max y (19 / 50) := sub_pos.2 (max_lt hy (by norm_num))
  have h : ∀ l, 1 - max y (19 / 50) ≤ 1 - rayTurn (l, y) := fun l =>
    sub_le_sub_left ((rayTurn_le_max l y).trans (max_le_max le_rfl (turnHeight_le l))) 1
  refine hc.surjective (tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const hm))
    (tendsto_atBot_mono' _ ?_ (tendsto_id.atBot_mul_const hm))
  · filter_upwards [eventually_ge_atTop 0] with l hl
    exact mul_le_mul_of_nonneg_left (h l) hl
  · filter_upwards [eventually_le_atBot 0] with l hl
    exact mul_le_mul_of_nonpos_left (h l) hl

/-- Near the holes the lines are vertical. -/
theorem rayPos_eq_of_near {l y y' : ℝ} (hy : y ≤ 1 / 100) (hy' : y' ≤ 1 / 100)
    (h : |rayPos (l, y) - 4 / 5| ≤ 1 / 20) : rayPos (l, y') = rayPos (l, y) := by
  have ht : 3 / 100 ≤ turnHeight l := by
    by_contra! h1
    have h2 : rayTurn (l, y) ≤ 3 / 100 :=
      (rayTurn_le_max l y).trans (max_le (by linarith) h1.le)
    have h3 := abs_le.1 h
    rw [rayPos_mk] at h3
    have h4 : 0 < l :=
      (mul_pos_iff_of_pos_right (show 0 < 1 - rayTurn (l, y) by linarith)).1 (by linarith)
    rw [turnHeight] at h1
    nlinarith
  have key : ∀ z ≤ 1 / 100, rayTurn (l, z) = turnHeight l + (ramp 1 - 1) / 50 := fun z hz => by
    rw [rayTurn_mk, ramp_of_one_le (by linarith)]
    ring
  rw [rayPos_mk, rayPos_mk, key y hy, key y' hy']

/-- **The lines leave the disc transversally.** -/
theorem exists_hasDerivAt_rayPos_height {l y : ℝ} (hy : y < 1)
    (h : rayPos (l, y) ^ 2 + y ^ 2 ≤ 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun y => (1 - rayPos (l, y) ^ 2 - y ^ 2) / (1 - y) ^ 2) d y := by
  set T := smoothTransition (50 * (turnHeight l - y)) with hT
  set Y := rayTurn (l, y) with hY
  have h1 : HasDerivAt (fun y => rayTurn (l, y)) (1 - T) y := by
    have h2 := ((hasDerivAt_ramp _).comp y (((hasDerivAt_id' y).const_sub
      (turnHeight l)).const_mul 50)).div_const 50
    exact ((hasDerivAt_id' y).add h2).congr_deriv (by rw [← hT]; ring)
  have h2 := (h1.const_sub 1).const_mul l
  have h3 := ((((h2.fun_pow 2).const_sub 1).fun_sub (hasDerivAt_pow 2 y)).fun_div
    (((hasDerivAt_id' y).const_sub 1).fun_pow 2) (pow_ne_zero 2 (sub_pos.2 hy).ne'))
  refine ⟨2 * ((1 - y) - l ^ 2 * (1 - Y) * ((1 - Y) - (1 - T) * (1 - y))) / (1 - y) ^ 3, ?_,
    h3.congr_deriv ?_⟩
  · refine div_pos (mul_pos two_pos (sub_pos.2 ?_)) (pow_pos (sub_pos.2 hy) 3)
    rw [rayPos_mk, ← hY] at h
    have hT0 : 0 ≤ T := smoothTransition.nonneg _
    have hT1 : 0 ≤ (1 - T) * (1 - y) :=
      mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (sub_nonneg.2 hy.le)
    have hY1 : 0 < 1 - Y := sub_pos.2 (rayTurn_lt_one hy)
    have h4 : 0 ≤ l ^ 2 * (1 - Y) := by positivity
    rcases lt_or_ge y 0 with h5 | h5
    · nlinarith
    rcases le_or_gt (turnHeight l) y with h6 | h6
    · have h7 : T = 0 := smoothTransition.zero_of_nonpos (by linarith)
      rw [h7, hY, rayTurn_of_le h6]
      linarith
    · have h7 := sub_le_rayTurn l y
      have h8 := le_rayTurn l y
      rw [turnHeight] at h6 h7
      have h9 : l ^ 2 * (1 - Y) < 1 := by nlinarith [sq_nonneg l]
      nlinarith
  · have h4 := (sub_pos.2 hy).ne'
    rw [← hY]
    field_simp
    ring

/-- Near the highest point the lines are straight. -/
theorem rayPos_of_round {l y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (h : l * (1 - y) ≤ 2 * y - 1) :
    rayPos (l, y) = l * (1 - y) := by
  rw [rayPos_mk, rayTurn_of_le]
  rcases le_or_gt (19 / 50) y with h1 | h1
  · exact (turnHeight_le l).trans h1
  have h2 : (1 - 2 * y) ^ 2 ≤ l ^ 2 * (1 - y) ^ 2 := by
    nlinarith
  have h3 : (19 / 20 - 5 / 2 * y) * (1 - y) ^ 2 ≤ (1 - 2 * y) ^ 2 := by
    nlinarith [mul_nonneg hy (sq_nonneg (y - 39 / 100))]
  have h4 : 19 / 20 - 5 / 2 * y ≤ l ^ 2 :=
    le_of_mul_le_mul_right (h3.trans h2) (by nlinarith)
  rw [turnHeight]
  linarith

end FurtherProofs.KuperbergHennings

end
