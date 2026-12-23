/-
The hollow ball with one hole and the model solid torus `S¹ × B³`.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.HandleCalculus.Model.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The hollow ball with one hole and the model

In the variables `a = |z|²` and `b = |w|²` the hollow ball `{|z|² + |w|² ≤ 1, |w|² ≥ 1/2}` has
the corner `a = b = 1/2`, and the model with one hole is the round ball
`|q|² + (|u|² - 5/9)² ≤ 16/81`.  The map `(z, w) ↦ (u, q)` with `q = (4√2/9) z`, with `u` in the
direction of `w` and `|u|² = (5 + 4X)/9`, `X = (4b + 2a - 3)/√(1 - 2a)`, is a homeomorphism
between the two, smooth with smooth inverse away from the corner.

## Main definitions and results

* `HandleCalculus.HollowTorus.toModel`, `HandleCalculus.HollowTorus.ofModel`: the two maps.
* `HandleCalculus.HollowTorus.height_toModel`: the height of the image.
* `HandleCalculus.HollowTorus.ofModel_mem`, `HandleCalculus.HollowTorus.toModel_ofModel`,
  `HandleCalculus.HollowTorus.ofModel_toModel`: the maps are inverse to each other.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.HollowTorus

/-- `|z|²`. -/
def zSq (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- `|w|²`. -/
def wSq (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 2 ^ 2 + p 3 ^ 2

/-- The height coordinate `X = (4|w|² + 2|z|² - 3)/√(1 - 2|z|²)`. -/
def level (p : EuclideanSpace ℝ (Fin 4)) : ℝ := (4 * wSq p + 2 * zSq p - 3) / √(1 - 2 * zSq p)

/-- The factor by which `w` is stretched to give `u`. -/
def stretch (p : EuclideanSpace ℝ (Fin 4)) : ℝ := √((5 + 4 * level p) / 9 / wSq p)

/-- The factor `4√2/9` by which `z` is stretched to give `q`. -/
def scale : ℝ := 4 * √2 / 9

/-- The map of the hollow ball to the model. -/
def toModel (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[stretch p * p 2, stretch p * p 3, scale * p 0, scale * p 1]

/-- `|z|²` of the preimage of a point of the model. -/
def zSqInv (q : EuclideanSpace ℝ (Fin 4)) : ℝ := 81 / 32 * (q 2 ^ 2 + q 3 ^ 2)

/-- The height coordinate of a point of the model. -/
def levelInv (q : EuclideanSpace ℝ (Fin 4)) : ℝ := (9 * (q 0 ^ 2 + q 1 ^ 2) - 5) / 4

/-- `|w|²` of the preimage of a point of the model. -/
def wSqInv (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (levelInv q * √(1 - 2 * zSqInv q) + 3 - 2 * zSqInv q) / 4

/-- The map of the model to the hollow ball. -/
def ofModel (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 2 / scale, q 3 / scale, √(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) * q 0,
    √(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) * q 1]

/-- `|z|²` is continuous. -/
theorem continuous_zSq : Continuous zSq := by unfold zSq; fun_prop

/-- `|w|²` is continuous. -/
theorem continuous_wSq : Continuous wSq := by unfold wSq; fun_prop

/-- The square of the factor of `z`. -/
theorem scale_sq : scale ^ 2 = 32 / 81 := by
  rw [scale, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The factor of `z` is not zero. -/
theorem scale_ne_zero : scale ≠ 0 := by unfold scale; positivity

/-- The square of the norm. -/
theorem norm_sq (p : EuclideanSpace ℝ (Fin 4)) : ‖p‖ ^ 2 = zSq p + wSq p := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, zSq, wSq]
  ring

/-- The norm of the second coordinate. -/
theorem norm_secondCoord_sq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖Kirby.secondCoord p‖ ^ 2 = wSq p := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Kirby.secondCoord, wSq]
  ring

/-- The hollow ball with one hole in the two variables. -/
theorem mem_hollowBall_iff (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ Kirby.hollowBall {0} √(1 / 2) ↔ zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p := by
  rw [← norm_sq, ← norm_secondCoord_sq]
  simp only [Kirby.hollowBall, mem_ofPred_eq, mem_singleton_iff, forall_eq, sub_zero]
  exact and_congr (pow_le_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).symm
    (Real.sqrt_le_left (norm_nonneg _))

/-- The boundary of the hollow ball in the two variables. -/
theorem mem_hollowSphere_iff (p : EuclideanSpace ℝ (Fin 4)) :
    p ∈ Kirby.hollowSphere {0} √(1 / 2) ↔
      p ∈ Kirby.hollowBall {0} √(1 / 2) ∧ (zSq p + wSq p = 1 ∨ wSq p = 1 / 2) := by
  rw [← norm_sq, ← norm_secondCoord_sq]
  simp only [Kirby.hollowSphere, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, sub_zero]
  refine and_congr_right fun _ => or_congr
    (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).symm ?_
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _), eq_comm]

/-- On the hollow ball the height coordinate lies between `-√(1 - 2|z|²)` and `√(1 - 2|z|²)`. -/
theorem level_bounds {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) : |level p| ≤ √(1 - 2 * zSq p) := by
  have hz : 0 ≤ zSq p := by unfold zSq; positivity
  rcases (show 0 ≤ 1 - 2 * zSq p by linarith).eq_or_lt with h | h
  · simp [level, ← h]
  · rw [level, abs_div, abs_of_pos (sqrt_pos.2 h), div_le_iff₀ (sqrt_pos.2 h),
      mul_self_sqrt h.le, abs_le]
    constructor <;> linarith

/-- On the hollow ball the stretched `|w|²` is at least `1/9`. -/
theorem level_lower {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) : 1 / 9 ≤ (5 + 4 * level p) / 9 := by
  have h := (abs_le.1 ((level_bounds h1 h2).trans (Real.sqrt_le_one.2 (by
    have : 0 ≤ zSq p := by unfold zSq; positivity
    linarith)))).1
  linarith

/-- The image has `|q|² = (32/81)|z|²` and, where the stretched `|w|²` is not negative, has that
as its `|u|²`. -/
theorem toModel_coords {p : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wSq p)
    (hb : 0 ≤ (5 + 4 * level p) / 9) :
    (toModel p) 0 ^ 2 + (toModel p) 1 ^ 2 = (5 + 4 * level p) / 9 ∧
      (toModel p) 2 ^ 2 + (toModel p) 3 ^ 2 = 32 / 81 * zSq p := by
  constructor
  · have h : stretch p ^ 2 * wSq p = (5 + 4 * level p) / 9 := by
      rw [stretch, sq_sqrt (div_nonneg hb hw.le), div_mul_cancel₀ _ hw.ne']
    simpa [toModel, wSq, mul_pow, mul_add] using h
  · simp [toModel, zSq, mul_pow, mul_add, scale_sq]

/-- The height of the model at a point, in the variables of the preimage. -/
theorem height_eq (q : EuclideanSpace ℝ (Fin 4)) :
    Model.height 1 q = 16 / 81 * (levelInv q ^ 2 - (1 - 2 * zSqInv q)) := by
  simp [Model.height, Surface.StandardModel.profile, levelInv, zSqInv]
  ring

/-- The height of the image of a point of the hollow ball. -/
theorem height_toModel {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) :
    Model.height 1 (toModel p) = 16 / 81 * (level p ^ 2 - (1 - 2 * zSq p)) := by
  obtain ⟨hu, hq⟩ := toModel_coords (p := p) (by linarith)
    (le_trans (by norm_num) (level_lower h1 h2))
  rw [height_eq, levelInv, zSqInv, hu, hq]
  ring

/-- The image of the hollow ball lies in the model. -/
theorem toModel_mem {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) : toModel p ∈ Trisection.model 1 := by
  rw [Model.mem_model_iff, height_toModel h1 h2]
  have h := sq_le_sq' (abs_le.1 (level_bounds h1 h2)).1 (abs_le.1 (level_bounds h1 h2)).2
  rw [sq_sqrt (by linarith [show 0 ≤ zSq p by unfold zSq; positivity])] at h
  linarith

/-- A point of the hollow ball goes to the boundary of the model iff it is on the boundary. -/
theorem height_toModel_eq_zero_iff {p : EuclideanSpace ℝ (Fin 4)} (h1 : zSq p + wSq p ≤ 1)
    (h2 : 1 / 2 ≤ wSq p) :
    Model.height 1 (toModel p) = 0 ↔ zSq p + wSq p = 1 ∨ wSq p = 1 / 2 := by
  rw [height_toModel h1 h2]
  have hz : 0 ≤ zSq p := by unfold zSq; positivity
  rcases (show 0 ≤ 1 - 2 * zSq p by linarith).eq_or_lt with h | h
  · exact iff_of_true (by simp [level, ← h]) (Or.inr (by linarith))
  · have e : level p ^ 2 - (1 - 2 * zSq p) =
        8 * (2 * wSq p - 1) * (zSq p + wSq p - 1) / (1 - 2 * zSq p) := by
      rw [level, div_pow, sq_sqrt h.le, eq_div_iff h.ne', sub_mul, div_mul_cancel₀ _ h.ne']
      ring
    rw [e]
    constructor
    · intro h'
      have h'' : (2 * wSq p - 1) * (zSq p + wSq p - 1) = 0 := by
        field_simp at h'
        linarith
      rcases mul_eq_zero.1 h'' with h''' | h'''
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h' | h') <;> simp [h']

/-- The inverse map undoes the map where the denominators do not vanish. -/
theorem ofModel_toModel {p : EuclideanSpace ℝ (Fin 4)} (hw : 0 < wSq p)
    (hb : 0 < (5 + 4 * level p) / 9)
    (hl : 0 < 1 - 2 * zSq p ∨ (zSq p = 1 / 2 ∧ wSq p = 1 / 2)) :
    ofModel (toModel p) = p := by
  obtain ⟨hu, hq⟩ := toModel_coords hw hb.le
  have hz : zSqInv (toModel p) = zSq p := by rw [zSqInv, hq]; ring
  have hx : levelInv (toModel p) = level p := by rw [levelInv, hu]; ring
  have hwinv : wSqInv (toModel p) = wSq p := by
    rw [wSqInv, hz, hx]
    rcases hl with h | ⟨h, h'⟩
    · rw [level, div_mul_cancel₀ _ (sqrt_pos.2 h).ne']
      ring
    · rw [h, h']
      norm_num
  have hs : √(wSq p / ((5 + 4 * level p) / 9)) * stretch p = 1 := by
    rw [stretch, ← sqrt_mul (div_nonneg hw.le hb.le), div_mul_div_cancel₀' hw.ne',
      div_self hb.ne', sqrt_one]
  ext i
  unfold ofModel
  rw [hu, hwinv]
  fin_cases i <;> simp [toModel, scale_ne_zero, ← mul_assoc, hs]

/-- The inverse map takes the model to the hollow ball. -/
theorem ofModel_mem {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model 1) :
    zSq (ofModel q) = zSqInv q ∧ wSq (ofModel q) = wSqInv q ∧
      zSqInv q + wSqInv q ≤ 1 ∧ 1 / 2 ≤ wSqInv q ∧ 1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 := by
  have hh := Model.mem_model_iff.1 hq
  rw [height_eq] at hh
  have hz : 0 ≤ zSqInv q := by unfold zSqInv; positivity
  have hl : 0 ≤ 1 - 2 * zSqInv q := by nlinarith [sq_nonneg (levelInv q)]
  have hX : |levelInv q| ≤ √(1 - 2 * zSqInv q) := abs_le_sqrt (by linarith)
  have hsq := sq_sqrt hl
  have hr := sqrt_nonneg (1 - 2 * zSqInv q)
  have hb : 1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 := by
    have h1 := (abs_le.1 (hX.trans (Real.sqrt_le_one.2 (by linarith)))).1
    rw [levelInv] at h1
    linarith
  have hw1 : 1 / 2 ≤ wSqInv q := by
    unfold wSqInv
    nlinarith [(abs_le.1 hX).1]
  have hw2 : zSqInv q + wSqInv q ≤ 1 := by
    unfold wSqInv
    nlinarith [(abs_le.1 hX).2]
  refine ⟨?_, ?_, hw2, hw1, hb⟩
  · simp [zSq, ofModel, zSqInv, div_pow, scale_sq]
    ring
  · have h : √(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) = wSqInv q := by
      rw [sq_sqrt (div_nonneg (by linarith) (by linarith)), div_mul_cancel₀ _ (by linarith)]
    simpa [wSq, ofModel, mul_pow, mul_add] using h

/-- The map undoes the inverse map on the model. -/
theorem toModel_ofModel {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model 1) :
    toModel (ofModel q) = q := by
  obtain ⟨hz, hw, h1, h2, hb⟩ := ofModel_mem hq
  have hh := Model.mem_model_iff.1 hq
  rw [height_eq] at hh
  have hX : level (ofModel q) = levelInv q := by
    rw [level, hz, hw, wSqInv]
    rcases (show 0 ≤ 1 - 2 * zSqInv q by linarith).eq_or_lt with h | h
    · have h0 : levelInv q = 0 := sq_eq_zero_iff.1 ((sq_nonneg _).antisymm' (by linarith))
      simp [← h, h0]
    · rw [div_eq_iff (sqrt_pos.2 h).ne']
      ring
  have hb' : (5 + 4 * levelInv q) / 9 = q 0 ^ 2 + q 1 ^ 2 := by rw [levelInv]; ring
  have hs : stretch (ofModel q) * √(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) = 1 := by
    rw [stretch, hX, hw, hb', ← sqrt_mul (div_nonneg (by linarith) (by linarith)),
      div_mul_div_cancel₀' (by linarith : (q 0 ^ 2 + q 1 ^ 2) ≠ 0),
      div_self (by linarith), sqrt_one]
  ext i
  fin_cases i
  · show stretch (ofModel q) * (√(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) * q 0) = q 0
    rw [← mul_assoc, hs, one_mul]
  · show stretch (ofModel q) * (√(wSqInv q / (q 0 ^ 2 + q 1 ^ 2)) * q 1) = q 1
    rw [← mul_assoc, hs, one_mul]
  · exact mul_div_cancel₀ _ scale_ne_zero
  · exact mul_div_cancel₀ _ scale_ne_zero

/-- Away from the circles where its denominators vanish the map is smooth. -/
theorem contDiffAt_toModel {p : EuclideanSpace ℝ (Fin 4)} (hl : 0 < 1 - 2 * zSq p)
    (hw : 0 < wSq p) (hb : 0 < (5 + 4 * level p) / 9) : ContDiffAt ℝ ∞ toModel p := by
  have hz : ContDiffAt ℝ ∞ zSq p := by unfold zSq; fun_prop
  have hw' : ContDiffAt ℝ ∞ wSq p := by unfold wSq; fun_prop
  have hlev : ContDiffAt ℝ ∞ level p :=
    ((contDiffAt_const.mul hw').add (contDiffAt_const.mul hz) |>.sub contDiffAt_const).div
      ((contDiffAt_const.sub (contDiffAt_const.mul hz)).sqrt hl.ne') (sqrt_pos.2 hl).ne'
  have hs : ContDiffAt ℝ ∞ stretch p :=
    (((contDiffAt_const.add (contDiffAt_const.mul hlev)).div_const 9).div hw' hw.ne').sqrt
      (div_pos hb hw).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp only [toModel] <;> simp <;>
    first | exact hs.mul (by fun_prop) | fun_prop

/-- Where its denominators do not vanish the inverse map is smooth. -/
theorem contDiffAt_ofModel {q : EuclideanSpace ℝ (Fin 4)} (hl : 0 < 1 - 2 * zSqInv q)
    (hb : 0 < q 0 ^ 2 + q 1 ^ 2) (hw : 0 < wSqInv q) : ContDiffAt ℝ ∞ ofModel q := by
  have hz : ContDiffAt ℝ ∞ zSqInv q := by unfold zSqInv; fun_prop
  have hlev : ContDiffAt ℝ ∞ levelInv q := by unfold levelInv; fun_prop
  have hw' : ContDiffAt ℝ ∞ wSqInv q :=
    (((hlev.mul ((contDiffAt_const.sub (contDiffAt_const.mul hz)).sqrt hl.ne')).add
      contDiffAt_const).sub (contDiffAt_const.mul hz)).div_const 4
  have hs : ContDiffAt ℝ ∞ (fun q => √(wSqInv q / (q 0 ^ 2 + q 1 ^ 2))) q :=
    (hw'.div (by fun_prop) hb.ne').sqrt (div_pos hw hb).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp only [ofModel] <;> simp <;>
    first | exact hs.mul (by fun_prop) | fun_prop

/-- The map is continuous on the hollow ball, also at the corner: there `|X| ≤ √(1 - 2|z|²)`. -/
theorem continuousOn_toModel :
    ContinuousOn toModel {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} := by
  intro p hp
  have hz0 : 0 ≤ zSq p := by unfold zSq; positivity
  have hlev : ContinuousWithinAt level {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} p := by
    rcases (show 0 ≤ 1 - 2 * zSq p by linarith [hp.1, hp.2]).eq_or_lt with h | h
    · refine (squeeze_zero_norm' (f := level) (a := fun x => √(1 - 2 * zSq x)) ?_ ?_).congr'
        Filter.EventuallyEq.rfl |>.mono_right (le_of_eq ?_)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (Real.norm_eq_abs _).le.trans (level_bounds hx.1 hx.2)
      · have hc : Continuous fun x => √(1 - 2 * zSq x) := by unfold zSq; fun_prop
        have h' := (hc.tendsto p).mono_left
          (nhdsWithin_le_nhds (s := {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p}))
        simpa [← h] using h'
      · simp [level, ← h]
    · show ContinuousWithinAt
        (fun x => (4 * wSq x + 2 * zSq x - 3) / √(1 - 2 * zSq x)) _ p
      have hn : ContinuousAt (fun x => 4 * wSq x + 2 * zSq x - 3) p := by
        unfold wSq zSq; fun_prop
      have hd : ContinuousAt (fun x => √(1 - 2 * zSq x)) p := by unfold zSq; fun_prop
      exact (hn.div hd (sqrt_pos.2 h).ne').continuousWithinAt
  have hwc : ContinuousWithinAt wSq {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} p := by
    unfold wSq; fun_prop
  have hs : ContinuousWithinAt stretch {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} p :=
    continuous_sqrt.continuousAt.comp_continuousWithinAt
      (((continuousWithinAt_const.add (continuousWithinAt_const.mul hlev)).div_const 9).div hwc
        (by linarith [hp.2]))
  unfold toModel
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun i => ?_)
  have hc : ∀ j : Fin 4, ContinuousWithinAt (fun x : EuclideanSpace ℝ (Fin 4) => x j)
      {p | zSq p + wSq p ≤ 1 ∧ 1 / 2 ≤ wSq p} p := fun j => by fun_prop
  fin_cases i
  · exact hs.mul (hc 2)
  · exact hs.mul (hc 3)
  · exact continuousWithinAt_const.mul (hc 0)
  · exact continuousWithinAt_const.mul (hc 1)

end HandleCalculus.HollowTorus

end
