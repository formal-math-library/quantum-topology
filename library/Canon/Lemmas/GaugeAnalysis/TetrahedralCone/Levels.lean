/-
The coordinates of the standard chart at a tetrahedral point, up to a common factor.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.PairSum

/-!
# Height and levels

A point of four-space is carried to its height and to four levels, which are functions of the
squares of its coordinates.  Height and levels up to a common constant are coordinates of the
quotient by the even sign changes, away from the axes.  Near an axis its level is changed so that
across the axis the map is conformal up to a common factor.

## Main definitions

* `GaugeAnalysis.TetrahedralCone.height`, `GaugeAnalysis.TetrahedralCone.level`.
* `GaugeAnalysis.TetrahedralCone.coef`: the levels after the change near the axes.

## Main results

* `GaugeAnalysis.TetrahedralCone.contDiffAt_height`, `contDiffAt_coef`: they are smooth off the axes.
-/

open Finset Function InstantonWeb InstantonWeb.FlatModel
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {a : Fin 4 → ℝ} {v : Coord 4} {k : Fin 4}

/-- The squares of the coordinates. -/
def squares (v : Coord 4) (k : Fin 4) : ℝ := v k ^ 2

theorem squares_nonneg (v : Coord 4) (k : Fin 4) : 0 ≤ squares v k := sq_nonneg _

/-- The height of a point. -/
def height (v : Coord 4) : ℝ := (∏ k, v k) / √(pairSum (squares v))

/-- The product of some of the numbers, divided by the sum of the products of pairs. -/
def share (a : Fin 4 → ℝ) (S : Finset (Fin 4)) : ℝ := (∏ l ∈ S, a l) / pairSum a

theorem share_nonneg (ha : ∀ k, 0 ≤ a k) (S : Finset (Fin 4)) : 0 ≤ share a S :=
  div_nonneg (prod_nonneg fun l _ => ha l) (pairSum_nonneg ha)

/-- The levels. -/
def level (a : Fin 4 → ℝ) (k : Fin 4) : ℝ := a k - share a (univ.erase k)

/-- The sum of the other numbers. -/
def rest (a : Fin 4 → ℝ) (k : Fin 4) : ℝ := ∑ l, a l - a k

/-- A smooth function that is one if the other numbers are very small. -/
def near (a : Fin 4 → ℝ) (k : Fin 4) : ℝ := ramp ((∑ l, a l) / (18 * rest a k))

/-- The levels, changed if all other numbers are small. -/
def coef (a : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  level a k + near a k *
    (3 / 2 * a k * ((∑ l ∈ univ.erase k, level a l) / rest a k) - level a k)

/-- The points with at least two coordinates that are not zero. -/
def offAxes : Set (Coord 4) := {v | ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0}

theorem isOpen_offAxes : IsOpen offAxes := by
  have h : offAxes = ⋃ (i) (j) (_ : i ≠ j), {v : Coord 4 | v i ≠ 0} ∩ {v | v j ≠ 0} := by
    ext v
    simp only [offAxes, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  have ho (i : Fin 4) : IsOpen {v : Coord 4 | v i ≠ 0} :=
    isOpen_ne_fun (PiLp.continuous_apply 2 _ i) continuous_const
  rw [h]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => (ho i).inter (ho j)

theorem pairSum_squares_pos (hv : v ∈ offAxes) : 0 < pairSum (squares v) := by
  obtain ⟨i, j, hij, hi, hj⟩ := hv
  exact pairSum_pos (squares_nonneg v) hij (by simpa [squares] using sq_pos_of_ne_zero hi)
    (by simpa [squares] using sq_pos_of_ne_zero hj)

theorem rest_nonneg (ha : ∀ k, 0 ≤ a k) (k : Fin 4) : 0 ≤ rest a k :=
  sub_nonneg.2 (single_le_sum (fun l _ => ha l) (mem_univ k))

theorem le_rest (ha : ∀ k, 0 ≤ a k) {l : Fin 4} (h : l ≠ k) : a l ≤ rest a k := by
  have := add_le_sum (fun l _ => ha l) (mem_univ k) (mem_univ l) h.symm
  rw [rest]
  linarith

theorem rest_squares_pos (hv : v ∈ offAxes) (k : Fin 4) : 0 < rest (squares v) k := by
  obtain ⟨i, j, hij, hi, hj⟩ := hv
  obtain ⟨l, hl, h0⟩ : ∃ l, l ≠ k ∧ v l ≠ 0 := by
    by_cases h : i = k
    · exact ⟨j, fun e => hij (h.trans e.symm), hj⟩
    · exact ⟨i, h, hi⟩
  exact (sq_pos_of_ne_zero h0).trans_le (le_rest (squares_nonneg v) hl)

theorem near_nonneg (a : Fin 4 → ℝ) (k : Fin 4) : 0 ≤ near a k := ramp_nonneg _

/-- Where the level of an axis is changed, the other numbers are small. -/
theorem rest_lt_of_near (ha : ∀ k, 0 ≤ a k) (h : near a k ≠ 0) :
    0 < rest a k ∧ 70 * rest a k < ∑ l, a l := by
  have h0 : 0 < rest a k := (rest_nonneg ha k).lt_of_ne' fun h0 => h (by
    rw [near, h0, mul_zero, div_zero, ramp_eq_zero (by norm_num)])
  refine ⟨h0, ?_⟩
  by_contra h1
  refine h (ramp_eq_zero ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The other numbers are small -/

/-- If the other numbers are small, a share with the large one does not depend on it. -/
theorem share_eq_of_small (ha : ∀ k, 0 ≤ a k) (h0 : 0 < rest a k)
    (h : 70 * rest a k ≤ ∑ l, a l) {S : Finset (Fin 4)} (hk : k ∈ S) :
    share a S = (∏ l ∈ S.erase k, a l) / rest a k := by
  have hk0 : 0 < a k := by
    rw [rest] at h h0
    linarith
  rw [share, pairSum_eq_of_small ha h, ← mul_prod_erase S a hk]
  exact mul_div_mul_left _ _ hk0.ne'

/-- The sum of the products of two of the other numbers. -/
theorem sum_prod_erase (a : Fin 4 → ℝ) (k : Fin 4) :
    ∑ l ∈ univ.erase k, ∏ i ∈ (univ.erase l).erase k, a i = pairs (update a k 0) := by
  have e0 : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  fin_cases k <;> simp [e0, e1, e2, e3, pairs, update, erase_insert_eq_erase,
    erase_insert_of_ne] <;> ring

/-- The sum of the other levels if the other numbers are small. -/
theorem sum_level_eq (ha : ∀ k, 0 ≤ a k) (h0 : 0 < rest a k) (h : 70 * rest a k ≤ ∑ l, a l) :
    ∑ l ∈ univ.erase k, level a l = rest a k - pairs (update a k 0) / rest a k := by
  rw [← sum_prod_erase, sum_div, rest, ← sum_erase_eq_sub (mem_univ k), ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [level, share_eq_of_small ha h0 h (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, mem_univ k⟩), rest,
    ← sum_erase_eq_sub (mem_univ k)]

theorem pairs_update_zero_le (a : Fin 4 → ℝ) (k : Fin 4) :
    pairs (update a k 0) ≤ rest a k ^ 2 / 3 := by
  fin_cases k <;> simp [pairs, rest, Fin.sum_univ_four, update]
  · nlinarith [sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 2 - a 3)]
  · nlinarith [sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3), sq_nonneg (a 2 - a 3)]
  · nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 3), sq_nonneg (a 1 - a 3)]
  · nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 1 - a 2)]

/-- The other levels have at least two thirds of the sum of the other numbers. -/
theorem le_sum_level (ha : ∀ k, 0 ≤ a k) (h0 : 0 < rest a k) (h : 70 * rest a k ≤ ∑ l, a l) :
    2 / 3 ≤ (∑ l ∈ univ.erase k, level a l) / rest a k := by
  rw [sum_level_eq ha h0 h, le_div_iff₀ h0]
  have := div_le_div_of_nonneg_right (pairs_update_zero_le a k) h0.le
  have e : rest a k ^ 2 / 3 / rest a k = rest a k / 3 := by
    field_simp
  linarith

/-! ### Homogeneity -/

theorem squares_smul (r : ℝ) (v : Coord 4) : squares (r • v) = r ^ 2 • squares v :=
  funext fun k => by simp [squares, mul_pow]

theorem height_smul {r : ℝ} (hr : 0 < r) (v : Coord 4) : height (r • v) = r ^ 2 • height v := by
  rw [height, squares_smul, pairSum_smul, ← pow_mul, Real.sqrt_mul (by positivity),
    show r ^ (2 * 2) = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.prod_univ_four, height]
  field_simp

/-! ### Smoothness off the axes -/

theorem contDiffAt_squares (v : Coord 4) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => squares v k) v :=
  (contDiffAt_piLp_apply (p := 2)).pow 2

theorem contDiffAt_sum_squares (v : Coord 4) :
    ContDiffAt ℝ ∞ (fun v => ∑ l, squares v l) v :=
  .sum fun l _ => contDiffAt_squares v l

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiffAt_small (hv : v ≠ 0) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => small (squares v) k) v := by
  by_cases h : v k = 0
  · have hs : 0 < ∑ l, squares v l := by
      obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
        by_contra h
        exact hv (coord_ext fun l => by_contra fun hl => h ⟨l, hl⟩)
      exact (sq_pos_of_ne_zero hl).trans_le
        (single_le_sum (f := squares v) (fun l _ => squares_nonneg v l) (mem_univ l))
    refine (contDiffAt_squares v k).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 v, 70 * squares y k < ∑ l, squares y l :=
      ((continuousAt_const.mul (contDiffAt_squares v k).continuousAt).eventually_lt
        (contDiffAt_sum_squares v).continuousAt (by simpa [squares, h] using hs))
    filter_upwards [h1] with y hy using small_eq_self (squares_nonneg y) hy.le
  · exact (contDiffAt_squares v k).mul (contDiff_ramp.contDiffAt.comp v
      ((contDiffAt_sum_squares v).div (contDiffAt_squares v k) (pow_ne_zero 2 h)))

theorem ne_zero_of_offAxes (hv : v ∈ offAxes) : v ≠ 0 := by
  obtain ⟨i, -, -, hi, -⟩ := hv
  rintro rfl
  exact hi rfl

theorem contDiffAt_pairs {f : Coord 4 → Fin 4 → ℝ}
    (h : ∀ k, ContDiffAt ℝ ∞ (fun v => f v k) v) : ContDiffAt ℝ ∞ (fun v => pairs (f v)) v := by
  unfold pairs
  exact (((((h 0).mul (h 1)).add ((h 0).mul (h 2))).add ((h 0).mul (h 3))).add
    ((h 1).mul (h 2))).add ((h 1).mul (h 3)) |>.add ((h 2).mul (h 3))

theorem contDiffAt_pairSum (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => pairSum (squares v)) v :=
  (contDiffAt_pairs (contDiffAt_squares v)).sub (contDiffAt_pairs (contDiffAt_small hv))

theorem contDiffAt_height (hv : v ∈ offAxes) : ContDiffAt ℝ ∞ height v :=
  (contDiffAt_prod fun _ _ => contDiffAt_piLp_apply (p := 2)).div
    ((contDiffAt_pairSum (ne_zero_of_offAxes hv)).sqrt (pairSum_squares_pos hv).ne')
    (Real.sqrt_pos.2 (pairSum_squares_pos hv)).ne'

theorem contDiffAt_share (hv : v ∈ offAxes) (S : Finset (Fin 4)) :
    ContDiffAt ℝ ∞ (fun v => share (squares v) S) v :=
  (contDiffAt_prod fun l _ => contDiffAt_squares v l).div
    (contDiffAt_pairSum (ne_zero_of_offAxes hv)) (pairSum_squares_pos hv).ne'

theorem contDiffAt_level (hv : v ∈ offAxes) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => level (squares v) k) v :=
  (contDiffAt_squares v k).sub (contDiffAt_share hv _)

theorem contDiffAt_rest (v : Coord 4) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => rest (squares v) k) v :=
  (contDiffAt_sum_squares v).sub (contDiffAt_squares v k)

theorem contDiffAt_near (hv : v ∈ offAxes) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => near (squares v) k) v :=
  contDiff_ramp.contDiffAt.comp v ((contDiffAt_sum_squares v).div
    (contDiffAt_const.mul (contDiffAt_rest v k))
    (mul_ne_zero (by norm_num) (rest_squares_pos hv k).ne'))

theorem contDiffAt_coef (hv : v ∈ offAxes) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun v => coef (squares v) k) v :=
  (contDiffAt_level hv k).add ((contDiffAt_near hv k).mul
    (((contDiffAt_const.mul (contDiffAt_squares v k)).mul
      ((ContDiffAt.sum fun l _ => contDiffAt_level hv l).div (contDiffAt_rest v k)
        (rest_squares_pos hv k).ne')).sub (contDiffAt_level hv k)))

end GaugeAnalysis.TetrahedralCone
