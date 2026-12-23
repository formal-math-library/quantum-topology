/-
An explicit double covering of the ball by the solid torus, branched along two chords.
-/
import Canon.Knot.BallTangle.Trivial
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Links3.BranchedCover.SolidTorus

/-!
# The solid torus over the ball

With `u = a + ib` in the closed unit disc and `w = c + is` on the unit circle, the map `(u, w) ↦ (a,
c √(1 + b²), b s) / √(1 + c²)` sends the solid torus onto the closed unit ball of `ℝ³`.  Its fibres
are the orbits of the involution `(u, w) ↦ (ū, w̄)`, and the fixed points go to two parallel chords.

## Main results

* `BranchedCover.torusVec_eq_iff`, `BranchedCover.exists_torusVec_eq`: the map induces a bijection
  of the quotient onto the ball.
* `BranchedCover.chordPair`: the trivial tangle of the two chords.
-/

open Metric Set Topology
open Knot.BallCurve
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- The map `(u, w) ↦ (a, c √(1 + b²), b s) / √(1 + c²)`, with `u = a + ib` and `w = c + is`. -/
def torusVec (u w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (√(1 + w.re ^ 2))⁻¹ • vec u.re (w.re * √(1 + u.im ^ 2)) (u.im * w.im)

theorem continuous_torusVec : Continuous fun x : ℂ × ℂ => torusVec x.1 x.2 := by
  have h : Continuous fun x : ℂ × ℂ => (√(1 + x.2.re ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  refine h.smul ?_
  unfold vec
  fun_prop

theorem re_sq_add_im_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_apply (w : ℂ)
  rw [Circle.normSq_coe] at h
  linarith

/-- The distance of the image from the centre of the ball. -/
theorem norm_sq_torusVec (u : ℂ) (w : Circle) :
    ‖torusVec u w‖ ^ 2 * (1 + (w : ℂ).re ^ 2) = ‖u‖ ^ 2 + (w : ℂ).re ^ 2 := by
  have hw := re_sq_add_im_sq w
  have h1 : 0 < 1 + (w : ℂ).re ^ 2 := by positivity
  have h2 : (√(1 + u.im ^ 2)) ^ 2 = 1 + u.im ^ 2 := Real.sq_sqrt (by positivity)
  rw [torusVec, norm_smul, mul_pow, norm_sq_vec, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt h1.le, Complex.sq_norm, Complex.normSq_apply, mul_right_comm,
    inv_mul_cancel₀ h1.ne']
  linear_combination (w : ℂ).re ^ 2 * h2 + u.im ^ 2 * hw

theorem norm_torusVec_lt_one_iff (u : ℂ) (w : Circle) : ‖torusVec u w‖ < 1 ↔ ‖u‖ < 1 := by
  have h := norm_sq_torusVec u w
  have h1 : 0 < 1 + (w : ℂ).re ^ 2 := by positivity
  rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg u)]
  constructor <;> intro h' <;> nlinarith

theorem norm_torusVec_le_one_iff (u : ℂ) (w : Circle) : ‖torusVec u w‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have h := norm_sq_torusVec u w
  have h1 : 0 < 1 + (w : ℂ).re ^ 2 := by positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg u)]
  constructor <;> intro h' <;> nlinarith

/-- The squares `b²` and `c²` are determined by the image. -/
theorem not_lt_of_ratio_eq {B C B' C' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC : 0 ≤ C)
    (hC' : C' ≤ 1) (h1 : C * (1 + B) * (1 + C') = C' * (1 + B') * (1 + C))
    (h2 : B * (1 - C) * (1 + C') = B' * (1 - C') * (1 + C)) : ¬ C < C' := by
  intro h
  have hBB : B ≤ B' := by
    by_contra hlt
    push Not at hlt
    have h3 : (1 - C') * (1 + C) < (1 - C) * (1 + C') := by linarith
    have h4 : B * ((1 - C') * (1 + C)) < B * ((1 - C) * (1 + C')) :=
      mul_lt_mul_of_pos_left h3 (hB'.trans_lt hlt)
    have h5 : B' * ((1 - C') * (1 + C)) ≤ B * ((1 - C') * (1 + C)) :=
      mul_le_mul_of_nonneg_right hlt.le (mul_nonneg (by linarith) (by linarith))
    linarith
  have h3 : C * (1 + C') < C' * (1 + C) := by linarith
  have h4 : (1 + B) * (C * (1 + C')) < (1 + B) * (C' * (1 + C)) :=
    mul_lt_mul_of_pos_left h3 (by linarith)
  have h5 : (1 + B) * (C' * (1 + C)) ≤ (1 + B') * (C' * (1 + C)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hC.trans h.le) (by linarith))
  linarith

theorem eq_and_eq_of_ratio_eq {B C B' C' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (hC' : 0 ≤ C') (hC1' : C' ≤ 1)
    (h1 : C * (1 + B) * (1 + C') = C' * (1 + B') * (1 + C))
    (h2 : B * (1 - C) * (1 + C') = B' * (1 - C') * (1 + C)) : C = C' ∧ B = B' := by
  have h : C = C' := le_antisymm (not_lt.1 (not_lt_of_ratio_eq hB' hB hC' hC1 h1.symm h2.symm))
    (not_lt.1 (not_lt_of_ratio_eq hB hB' hC hC1' h1 h2))
  subst h
  refine ⟨rfl, ?_⟩
  have h3 : 0 < 1 + C := by linarith
  have h4 := mul_right_cancel₀ h3.ne' h1
  have h5 := mul_right_cancel₀ h3.ne' h2
  linarith

/-- **The fibres of the map** are the orbits of the involution `(u, w) ↦ (ū, w̄)`. -/
theorem torusVec_eq_iff (u u' : ℂ) (w w' : Circle) : torusVec u w = torusVec u' w' ↔
    u' = u ∧ w' = w ∨ u' = starRingEnd ℂ u ∧ w' = w⁻¹ := by
  constructor
  · intro h
    have hw := re_sq_add_im_sq w
    have hw' := re_sq_add_im_sq w'
    have key : u'.re = u.re ∧ (w' : ℂ).re = (w : ℂ).re ∧
        (u'.im = u.im ∧ (w' : ℂ).im = (w : ℂ).im ∨
          u'.im = -u.im ∧ (w' : ℂ).im = -(w : ℂ).im) := by
      rw [torusVec, torusVec, smul_vec, smul_vec, vec_eq_iff] at h
      generalize u.re = a at *
      generalize u.im = b at *
      generalize (w : ℂ).re = c at *
      generalize (w : ℂ).im = s at *
      generalize u'.re = a' at *
      generalize u'.im = b' at *
      generalize (w' : ℂ).re = c' at *
      generalize (w' : ℂ).im = s' at *
      obtain ⟨hX, hY, hZ⟩ := h
      have hr : 0 < √(1 + c ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hr' : 0 < √(1 + c' ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hd : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hd2 : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hd2' : √(1 + b' ^ 2) ^ 2 = 1 + b' ^ 2 := Real.sq_sqrt (by positivity)
      have hr2 : √(1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
      have hr2' : √(1 + c' ^ 2) ^ 2 = 1 + c' ^ 2 := Real.sq_sqrt (by positivity)
      rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hr.ne' hr'.ne'] at hX hY hZ
      have h1 : c ^ 2 * (1 + b ^ 2) * (1 + c' ^ 2) = c' ^ 2 * (1 + b' ^ 2) * (1 + c ^ 2) := by
        rw [← hd2, ← hd2', ← hr2, ← hr2', ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, hY]
      have h2 : b ^ 2 * (1 - c ^ 2) * (1 + c' ^ 2) = b' ^ 2 * (1 - c' ^ 2) * (1 + c ^ 2) := by
        rw [show 1 - c ^ 2 = s ^ 2 by linarith, show 1 - c' ^ 2 = s' ^ 2 by linarith, ← hr2, ← hr2',
          ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, hZ]
      obtain ⟨hC, hB⟩ := eq_and_eq_of_ratio_eq (sq_nonneg b) (sq_nonneg b') (sq_nonneg c)
        (by nlinarith [sq_nonneg s]) (sq_nonneg c') (by nlinarith [sq_nonneg s']) h1 h2
      rw [← hC] at hX hY hZ
      rw [← hB] at hY
      replace hX := mul_right_cancel₀ hr.ne' hX
      replace hY := mul_right_cancel₀ hd.ne' (mul_right_cancel₀ hr.ne' hY)
      replace hZ := mul_right_cancel₀ hr.ne' hZ
      refine ⟨hX.symm, hY.symm, ?_⟩
      have hs : s ^ 2 = s' ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hB with rfl | rfl <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · have : b * s' = 0 := by linarith
        rcases mul_eq_zero.1 this with rfl | rfl
        · exact Or.inr ⟨by simp, by simp⟩
        · exact Or.inl ⟨rfl, by simp⟩
      · have : b' * s = 0 := by linarith
        rcases mul_eq_zero.1 this with rfl | rfl
        · exact Or.inl ⟨by simp, rfl⟩
        · exact Or.inr ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
    obtain ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := key
    · exact Or.inl ⟨Complex.ext h1 h3, Circle.ext (Complex.ext h2 h4)⟩
    · refine Or.inr ⟨Complex.ext h1 h3, Circle.ext (Complex.ext ?_ ?_)⟩
      · rw [Circle.coe_inv_eq_conj, Complex.conj_re, h2]
      · rw [Circle.coe_inv_eq_conj, Complex.conj_im, h4]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [torusVec]

/-- Every pair of squares `y`, `z` is reached by some `B = b²` and `C = c²`. -/
theorem exists_ratio {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ C ≤ 1 ∧
    y * (1 + C) = C * (1 + B) ∧ z * (1 + C) = B * (1 - C) := by
  rcases hz.eq_or_lt with rfl | hz
  · rcases le_total y (1 / 2) with h | h
    · have h1 : 0 < 1 - y := by linarith
      refine ⟨0, y / (1 - y), le_rfl, by positivity, (div_le_one h1).2 (by linarith), ?_, by simp⟩
      field_simp
      ring
    · exact ⟨2 * y - 1, 1, by linarith, zero_le_one, le_rfl, by ring, by ring⟩
  · have hf : ContinuousOn (fun C : ℝ => C * (1 - C + z * (1 + C)) - y * (1 - C ^ 2))
        (Icc 0 1) := by
      fun_prop
    obtain ⟨C, ⟨hC0, hC1⟩, hC⟩ := intermediate_value_Icc zero_le_one hf
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hy, by norm_num; linarith⟩)
    simp only at hC
    have hne : C ≠ 1 := by
      rintro rfl
      linarith
    have h1 : 0 < 1 - C := by
      have := lt_of_le_of_ne hC1 hne
      linarith
    refine ⟨z * (1 + C) / (1 - C), C, by positivity, hC0, hC1, ?_, (div_mul_cancel₀ _ h1.ne').symm⟩
    field_simp
    linarith

/-- **The map is onto**: every vector of `ℝ³` is the image of a point of `ℂ × S¹`. -/
theorem exists_torusVec_eq (v : EuclideanSpace ℝ (Fin 3)) : ∃ (u : ℂ) (w : Circle),
    torusVec u w = v := by
  obtain ⟨B, C, hB, hC, hC1, h1, h2⟩ := exists_ratio (sq_nonneg (v 1)) (sq_nonneg (v 2))
  have hK : 0 < 1 + C := by linarith
  have hr : 0 < √(1 + C) := Real.sqrt_pos.2 hK
  have hd : 0 < √(1 + B) := Real.sqrt_pos.2 (by linarith)
  have hr2 : √(1 + C) ^ 2 = 1 + C := Real.sq_sqrt hK.le
  have hd2 : √(1 + B) ^ 2 = 1 + B := Real.sq_sqrt (by linarith)
  have hc : (v 1 * √(1 + C) / √(1 + B)) ^ 2 = C := by
    rw [div_pow, mul_pow, hr2, hd2, h1, mul_div_cancel_right₀ _ (by linarith)]
  obtain ⟨s, hs, hbs⟩ : ∃ s : ℝ, s ^ 2 = 1 - C ∧ √B * s = v 2 * √(1 + C) := by
    rcases hB.eq_or_lt with rfl | hB
    · refine ⟨√(1 - C), Real.sq_sqrt (by linarith), ?_⟩
      have : v 2 ^ 2 = 0 := by
        rw [zero_mul] at h2
        exact (mul_eq_zero.1 h2).resolve_right hK.ne'
      simp [pow_eq_zero_iff two_ne_zero |>.1 this]
    · have hb := Real.sqrt_pos.2 hB
      refine ⟨v 2 * √(1 + C) / √B, ?_, mul_div_cancel₀ _ hb.ne'⟩
      rw [div_pow, mul_pow, hr2, Real.sq_sqrt hB.le, h2, mul_div_cancel_left₀ _ hB.ne']
  refine ⟨⟨v 0 * √(1 + C), √B⟩, ⟨⟨v 1 * √(1 + C) / √(1 + B), s⟩, ?_⟩, ?_⟩
  · refine mem_sphere_zero_iff_norm.2
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination hc + hs
  · rw [torusVec, smul_vec]
    simp only [hc, Real.sq_sqrt hB, hbs, div_mul_cancel₀ _ hd.ne']
    rw [eq_vec v]
    refine vec_eq_iff.2 ⟨?_, ?_, ?_⟩ <;> simp <;> field_simp

/-- The map of the solid torus onto the closed unit ball. -/
def torusMap (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨torusVec x.1 x.2, mem_closedBall_zero_iff.2
    ((norm_torusVec_le_one_iff _ _).2 (mem_closedBall_zero_iff.1 x.1.2))⟩

theorem continuous_torusMap : Continuous torusMap :=
  (continuous_torusVec.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem surjective_torusMap : Function.Surjective torusMap := fun y => by
  obtain ⟨u, w, h⟩ := exists_torusVec_eq y
  refine ⟨(⟨u, mem_closedBall_zero_iff.2 ((norm_torusVec_le_one_iff u w).1 ?_)⟩, w), Subtype.ext h⟩
  rw [h]
  exact mem_closedBall_zero_iff.1 y.2

theorem isQuotientMap_torusMap : IsQuotientMap torusMap :=
  continuous_torusMap.isClosedMap.isQuotientMap continuous_torusMap surjective_torusMap

/-- The map of the boundary torus onto the unit sphere. -/
def pillowcaseMap (x : Circle × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨torusVec x.1 x.2, mem_sphere_zero_iff_norm.2 (le_antisymm
    ((norm_torusVec_le_one_iff _ _).2 (Circle.norm_coe x.1).le)
    (not_lt.1 ((norm_torusVec_lt_one_iff _ _).not.2 (Circle.norm_coe x.1).not_lt)))⟩

theorem continuous_pillowcaseMap : Continuous pillowcaseMap :=
  (continuous_torusVec.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem surjective_pillowcaseMap : Function.Surjective pillowcaseMap := fun y => by
  obtain ⟨u, w, h⟩ := exists_torusVec_eq y
  have hy := mem_sphere_zero_iff_norm.1 y.2
  have hu : ‖u‖ = 1 := by
    refine le_antisymm ((norm_torusVec_le_one_iff u w).1 ?_)
      (not_lt.1 ((norm_torusVec_lt_one_iff u w).not.1 ?_))
    · rw [h, hy]
    · rw [h, hy]
      exact lt_irrefl 1
  exact ⟨(⟨u, mem_sphere_zero_iff_norm.2 hu⟩, w), Subtype.ext h⟩

theorem isQuotientMap_pillowcaseMap : IsQuotientMap pillowcaseMap :=
  continuous_pillowcaseMap.isClosedMap.isQuotientMap continuous_pillowcaseMap
    surjective_pillowcaseMap

/-- The fibres of the map of the boundary torus are the orbits of the inversion. -/
theorem pillowcaseMap_eq_iff (x y : Circle × Circle) :
    pillowcaseMap x = pillowcaseMap y ↔ y = x ∨ y = x⁻¹ := by
  rw [Subtype.ext_iff]
  refine (torusVec_eq_iff _ _ _ _).trans (or_congr ?_ ?_)
  · rw [Prod.ext_iff, Circle.coe_inj]
  · rw [Prod.ext_iff, ← Circle.coe_inv_eq_conj, Circle.coe_inj]
    rfl

/-- The parametrisation of the chord at height `ε / √2`. -/
def chordCurve (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) := (√2)⁻¹ • vec (2 * t - 1) ε 0

theorem hasDerivAt_chordCurve (ε t : ℝ) :
    HasDerivAt (chordCurve ε) ((√2)⁻¹ • vec 2 0 0) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact (hasDerivAt_vec h (hasDerivAt_const _ _) (hasDerivAt_const _ _)).const_smul (√2)⁻¹

theorem contDiff_chordCurve (ε : ℝ) : ContDiff ℝ ∞ (chordCurve ε) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => vec (2 * t - 1) ε 0 :=
    contDiff_vec (by fun_prop) contDiff_const contDiff_const
  exact h.const_smul (√2)⁻¹

theorem norm_sq_chordCurve (ε t : ℝ) : ‖chordCurve ε t‖ ^ 2 = ((2 * t - 1) ^ 2 + ε ^ 2) / 2 := by
  rw [chordCurve, norm_smul, mul_pow, norm_sq_vec, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt zero_le_two]
  ring

theorem inner_chordCurve (ε t : ℝ) :
    inner ℝ (deriv (chordCurve ε) t) (chordCurve ε t - 0) = 2 * t - 1 := by
  rw [(hasDerivAt_chordCurve ε t).deriv, sub_zero, chordCurve, real_inner_smul_left,
    real_inner_smul_right, inner_vec, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  ring

/-- The height of the first or of the second chord, times `√2`. -/
def chordSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem chordSign_sq (i : Fin 2) : chordSign i ^ 2 = 1 := by
  unfold chordSign
  split_ifs <;> norm_num

theorem chordSign_injective : Function.Injective chordSign := fun i j h => by
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [chordSign] at h)

/-- **The trivial tangle of two chords** of the unit ball, the images of the fixed arcs. -/
def chordPair : Knot.BallTangle 0 1 where
  arcs := 2
  circles := 0
  arc i := chordCurve (chordSign i)
  circle j := j.elim0
  arc_contDiff i := contDiff_chordCurve _
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := by
    rw [(hasDerivAt_chordCurve _ t).deriv, Ne, smul_eq_zero, ← vec_zero, vec_eq_iff]
    simp
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := by
    have h2 : (√2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 two_pos).ne'
    obtain ⟨h3, h4, -⟩ := vec_eq_iff.1 (smul_right_injective _ h2 h)
    exact ⟨chordSign_injective h4, by linarith⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_ball i t ht := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_chordCurve, chordSign_sq]
    nlinarith [ht.1, ht.2]
  circle_mem_ball j := j.elim0
  arc_zero_mem_sphere i := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_chordCurve, chordSign_sq]
    norm_num
  arc_one_mem_sphere i := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_chordCurve, chordSign_sq]
    norm_num
  arc_zero_transverse i := by
    rw [inner_chordCurve]
    norm_num
  arc_one_transverse i := by
    rw [inner_chordCurve]
    norm_num

theorem isTrivial_chordPair : chordPair.IsTrivial := by
  refine ⟨rfl, fun x => x, ⟨contDiff_id.contDiffOn, fun _ hx => hx, fun x => x,
    contDiff_id.contDiffOn, fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    simp [chordPair, chordCurve]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

theorem mem_carrier_chordPair (v : EuclideanSpace ℝ (Fin 3)) : v ∈ chordPair.carrier ↔
    ∃ i : Fin 2, ∃ t ∈ Icc (0 : ℝ) 1, chordCurve (chordSign i) t = v := by
  constructor
  · rintro (hv | hv)
    · exact mem_iUnion.1 hv
    · obtain ⟨j, -⟩ := mem_iUnion.1 hv
      exact j.elim0
  · exact fun h => Or.inl (mem_iUnion.2 h)

/-- The chords are the image of the fixed arcs of complex conjugation. -/
theorem mem_chordPair_iff (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (y : EuclideanSpace ℝ (Fin 3)) ∈ chordPair.carrier ↔
      ∃ x, (x.1 : ℂ).im = 0 ∧ (x.2 : ℂ).im = 0 ∧ torusMap x = y := by
  rw [mem_carrier_chordPair]
  constructor
  · rintro ⟨i, t, ht, hty⟩
    refine ⟨(⟨((2 * t - 1 : ℝ) : ℂ), ?_⟩, ⟨(chordSign i : ℂ), ?_⟩), ?_, ?_, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · refine mem_sphere_zero_iff_norm.2
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, chordSign_sq]
    · exact Complex.ofReal_im _
    · exact Complex.ofReal_im _
    · rw [← hty]
      simp only [torusMap, torusVec, chordCurve, Complex.ofReal_re, Complex.ofReal_im, chordSign_sq,
        one_add_one_eq_two]
      simp
  · rintro ⟨x, h1, h2, rfl⟩
    have h3 := re_sq_add_im_sq x.2
    rw [h2, zero_pow two_ne_zero, add_zero] at h3
    have h4 : |(x.1 : ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 x.1.2)
    rw [abs_le] at h4
    obtain ⟨i, hi⟩ : ∃ i, chordSign i = (x.2 : ℂ).re := by
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h3) with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
    refine ⟨i, ((x.1 : ℂ).re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    change chordCurve _ _ = torusVec x.1 x.2
    rw [torusVec, chordCurve, h1, h2, h3, hi, one_add_one_eq_two, mul_div_cancel₀ _ two_ne_zero,
      add_sub_cancel_right]
    simp

/-! ### The map as a double branched covering, and two variants -/

/-- The involution `(u, w) ↦ (ū, w̄)` of the solid torus. -/
def conjTorus (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨starRingEnd ℂ x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩, x.2⁻¹)

theorem torusMap_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    torusMap x = torusMap y ↔ y = x ∨ y = conjTorus x := by
  rw [Subtype.ext_iff]
  refine (torusVec_eq_iff _ _ _ _).trans (or_congr ?_ ?_)
  · rw [Prod.ext_iff, Subtype.ext_iff]
  · rw [Prod.ext_iff, Subtype.ext_iff]
    rfl

theorem conjTorus_eq_self_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    conjTorus x = x ↔ (x.1 : ℂ).im = 0 ∧ (x.2 : ℂ).im = 0 := by
  rw [Prod.ext_iff, Subtype.ext_iff, ← Circle.coe_inj, ← Complex.conj_eq_iff_im,
    ← Complex.conj_eq_iff_im, ← Circle.coe_inv_eq_conj]
  rfl

/-- The open ball, as a subset of the closed one. -/
abbrev openBall : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1}

/-- **Over the open ball the map is a double covering branched along the two chords.** -/
theorem isDoubleBranchedCover_torusMap :
    Manifold3.IsDoubleBranchedCover (openBall.restrictPreimage torusMap)
      {y | (y : EuclideanSpace ℝ (Fin 3)) ∈ chordPair.carrier} := by
  have h := isDoubleBranchedCover_restrictPreimage_of_conj (τ := conjTorus) (fun x => ⟨rfl, rfl⟩)
    isQuotientMap_torusMap torusMap_eq_iff (S := openBall)
    (isOpen_lt (by fun_prop) continuous_const)
    fun x => norm_torusVec_lt_one_iff _ _
  convert h using 1
  ext y
  rw [mem_ofPred_eq, mem_chordPair_iff]
  exact exists_congr fun x => by rw [conjTorus_eq_self_iff, and_assoc]

/-- The quarter turn `(u, w) ↦ (iu, w)` of the solid torus. -/
def torusTurn : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun x := (⟨Complex.I * x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩, x.2)
  invFun x := (⟨-Complex.I * x.1, by simpa using mem_closedBall_zero_iff.1 x.1.2⟩, x.2)
  left_inv x := Prod.ext (Subtype.ext (by simp [← mul_assoc])) rfl
  right_inv x := Prod.ext (Subtype.ext (by simp [← mul_assoc])) rfl

/-- The map after a quarter turn of the solid torus is still a double covering branched along the
two chords. -/
theorem isDoubleBranchedCover_torusMap_turn :
    Manifold3.IsDoubleBranchedCover (openBall.restrictPreimage (torusMap ∘ torusTurn))
      {y | (y : EuclideanSpace ℝ (Fin 3)) ∈ chordPair.carrier} :=
  isDoubleBranchedCover_comp_homeomorph isDoubleBranchedCover_torusMap
    (torusTurn.subtype (p := fun x => x ∈ (torusMap ∘ torusTurn) ⁻¹' openBall)
      (q := fun x => x ∈ torusMap ⁻¹' openBall) fun _ => Iff.rfl)

/-- After the quarter turn the points `(1, 1)` and `(-1, 1)` have the same image. -/
theorem torusMap_turn_eq : torusMap (torusTurn (⟨1, by simp⟩, 1)) =
    torusMap (torusTurn (⟨-1, by simp⟩, 1)) :=
  (torusMap_eq_iff _ _).2 (Or.inr (Prod.ext (Subtype.ext (by simp [torusTurn, conjTorus]))
    inv_one.symm))

theorem norm_collapse (u : ℂ) :
    ‖(max ‖u‖ (1 / 2))⁻¹ • u‖ ≤ 1 ∧ (‖(max ‖u‖ (1 / 2))⁻¹ • u‖ < 1 ↔ ‖u‖ < 1 / 2) := by
  have h : 0 < max ‖u‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, inv_mul_lt_iff₀ h, mul_one]
  exact ⟨le_max_left _ _, by simp⟩

/-- The map of the solid torus to itself that collapses the part `|u| ≥ 1/2` onto the boundary and
stretches the rest. -/
def torusCollapse (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(max ‖(x.1 : ℂ)‖ (1 / 2))⁻¹ • (x.1 : ℂ), mem_closedBall_zero_iff.2 (norm_collapse _).1⟩, x.2)

theorem continuous_torusCollapse : Continuous torusCollapse := by
  have h : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (max ‖(x.1 : ℂ)‖ (1 / 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (lt_max_of_lt_right (by norm_num)).ne'
  exact ((h.smul (by fun_prop)).subtype_mk _).prodMk continuous_snd

/-- The boundary torus is kept pointwise. -/
theorem torusCollapse_of_norm_eq_one {x : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ = 1) :
    torusCollapse x = x := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (max ‖(x.1 : ℂ)‖ (1 / 2))⁻¹ • (x.1 : ℂ) = x.1
  rw [hx, max_eq_left (by norm_num), inv_one, one_smul]

/-- The point `(r, 1)` with `1/2 ≤ r ≤ 1` goes to `(1, 1)`. -/
theorem torusCollapse_ofReal {r : ℝ} (h : 1 / 2 ≤ r) (hr : (r : ℂ) ∈ closedBall (0 : ℂ) 1) :
    torusCollapse (⟨r, hr⟩, 1) = (⟨1, by simp⟩, 1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (max ‖(r : ℂ)‖ (1 / 2))⁻¹ • (r : ℂ) = 1
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), max_eq_left h, Complex.real_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one]

theorem torusMap_mem_openBall_iff (x : closedBall (0 : ℂ) 1 × Circle) :
    torusMap x ∈ openBall ↔ ‖(x.1 : ℂ)‖ < 1 := norm_torusVec_lt_one_iff _ _

/-- The stretching `u ↦ u/2` backwards. -/
theorem norm_half_smul (u : ℂ) : ‖(1 / 2 : ℝ) • u‖ = ‖u‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- Over the open ball the collapsed map is the map itself after a homeomorphism. -/
def collapseHomeomorph :
    ((torusMap ∘ torusCollapse) ⁻¹' openBall : Set _) ≃ₜ (torusMap ⁻¹' openBall : Set _) where
  toFun x := ⟨torusCollapse x, x.2⟩
  invFun y := ⟨(⟨(1 / 2 : ℝ) • (y.1.1 : ℂ), by
      have := mem_closedBall_zero_iff.1 y.1.1.2
      rw [mem_closedBall_zero_iff, norm_half_smul]
      linarith⟩, y.1.2), by
    refine (torusMap_mem_openBall_iff _).2 ((norm_collapse _).2.2 ?_)
    have := (torusMap_mem_openBall_iff _).1 y.2
    rw [norm_half_smul]
    linarith⟩
  left_inv x := by
    have h := (norm_collapse _).2.1 ((torusMap_mem_openBall_iff _).1 x.2)
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change (1 / 2 : ℝ) • (max ‖(x.1.1 : ℂ)‖ (1 / 2))⁻¹ • (x.1.1 : ℂ) = x.1.1
    rw [max_eq_right h.le, smul_inv_smul₀ (by norm_num)]
  right_inv y := by
    have h := (torusMap_mem_openBall_iff _).1 y.2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change (max ‖(1 / 2 : ℝ) • (y.1.1 : ℂ)‖ (1 / 2))⁻¹ • (1 / 2 : ℝ) • (y.1.1 : ℂ) = y.1.1
    rw [max_eq_right (by rw [norm_half_smul]; linarith), inv_smul_smul₀ (by norm_num)]
  continuous_toFun := (continuous_torusCollapse.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _ <;> fun_prop

/-- The collapsed map is over the open ball still a double covering branched along the two chords.
-/
theorem isDoubleBranchedCover_torusMap_collapse :
    Manifold3.IsDoubleBranchedCover (openBall.restrictPreimage (torusMap ∘ torusCollapse))
      {y | (y : EuclideanSpace ℝ (Fin 3)) ∈ chordPair.carrier} :=
  isDoubleBranchedCover_comp_homeomorph isDoubleBranchedCover_torusMap collapseHomeomorph

end BranchedCover

end
