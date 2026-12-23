/-
The profiles of the compression of a thickened ribbon graph towards its surface.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.RadialProfile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Profiles of the compression of a thickened ribbon graph

The compression works in three stages, each moving one coordinate. First the height over the
surface shrinks by a factor down to `ε`. Then the second coordinate of a vertex chart moves
towards the body, below from `-1` to above `-1 / 2` and, outside the columns of the legs, above
from `2` to below `5 / 4`. At last the distance from the legs shrinks by a factor down to `ε`. In
the chart of an edge the second stage does nothing and the third shrinks the coordinate across the
edge by that factor.

## Main definitions

* `LatticeConjectures.Skein.vertexShrink`, `LatticeConjectures.Skein.bandShrink`: the
  compression in the charts of vertices and of edges.

## Main results

* `LatticeConjectures.Skein.injective_vertexShrink`,
  `LatticeConjectures.Skein.det3_fderiv_vertexShrink_pos`: an embedding keeping the orientation.
* `LatticeConjectures.Skein.pullHeight_bounds`, `LatticeConjectures.Skein.neg_half_lt_pullHeight`,
  `LatticeConjectures.Skein.pullHeight_lt_top`: how far the second coordinate moves.
-/

open Real Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The first stage runs in the first third of the time. -/
def flattenTime (t : ℝ) : ℝ :=
  smoothTransition (3 * t)

/-- The second stage runs in the second third of the time. -/
def lowerTime (t : ℝ) : ℝ :=
  smoothTransition (3 * t - 1)

/-- The third stage runs in the last third of the time. -/
def gatherTime (t : ℝ) : ℝ :=
  smoothTransition (3 * t - 2)

/-- The factor of the height over the surface, down to `ε`. -/
def flattenFactor (ε t : ℝ) : ℝ :=
  1 - (1 - ε) * flattenTime t

/-- The factor of the distance from a leg, down to `ε`. -/
def gatherFactor (ε t : ℝ) : ℝ :=
  1 - (1 - ε) * gatherTime t

/-- A monotone function that is the position of the nearest leg near the legs. -/
def legCentre (x : ℝ) : ℝ :=
  -1 + smoothTransition (4 * (x + 5 / 8)) + smoothTransition (4 * (x - 3 / 8))

/-- The first coordinate in the third stage. -/
def pullAcross (ε t x : ℝ) : ℝ :=
  gatherFactor ε t * x + (1 - gatherFactor ε t) * legCentre x

/-- A weight that is `0` within `1 / 4` of a leg and `1` from `5 / 16` on. -/
def columnWeight (x : ℝ) : ℝ :=
  smoothTransition (((x - 1) ^ 2 - 1 / 16) * (256 / 9)) *
    smoothTransition ((x ^ 2 - 1 / 16) * (256 / 9)) *
      smoothTransition (((x + 1) ^ 2 - 1 / 16) * (256 / 9))

/-- The second coordinate in the second stage. -/
def pullHeight (t x y : ℝ) : ℝ :=
  y + lowerTime t * (3 / 2) * (expNegInvGlue (-y) - columnWeight x * expNegInvGlue y)

/-- The compression in the chart of a vertex. -/
def vertexShrink (ε t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (pullAcross ε t p.1, pullHeight t p.1 p.2.1, flattenFactor ε t * p.2.2)

/-- The compression in the chart of an edge. -/
def bandShrink (ε t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, gatherFactor ε t * q.2.1, flattenFactor ε t * q.2.2)

/-- The factor of the height lies between `ε` and one. -/
theorem flattenFactor_mem {ε : ℝ} (hε : ε ≤ 1) (t : ℝ) : flattenFactor ε t ∈ Icc ε 1 := by
  have h₁ := mul_nonneg (sub_nonneg.2 hε) (smoothTransition.nonneg (3 * t))
  have h₂ := mul_le_mul_of_nonneg_left (smoothTransition.le_one (3 * t)) (sub_nonneg.2 hε)
  constructor <;> simp only [flattenFactor, flattenTime] <;> linarith

/-- The factor of the height is positive. -/
theorem flattenFactor_pos {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) : 0 < flattenFactor ε t :=
  h₀.trans_le (flattenFactor_mem hε t).1

/-- The factor of the distance from a leg lies between `ε` and one. -/
theorem gatherFactor_mem {ε : ℝ} (hε : ε ≤ 1) (t : ℝ) : gatherFactor ε t ∈ Icc ε 1 := by
  have h₁ := mul_nonneg (sub_nonneg.2 hε) (smoothTransition.nonneg (3 * t - 2))
  have h₂ := mul_le_mul_of_nonneg_left (smoothTransition.le_one (3 * t - 2)) (sub_nonneg.2 hε)
  constructor <;> simp only [gatherFactor, gatherTime] <;> linarith

/-- The factor of the distance from a leg is positive. -/
theorem gatherFactor_pos {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) : 0 < gatherFactor ε t :=
  h₀.trans_le (gatherFactor_mem hε t).1

/-- At the time `0` nothing moves, in the chart of a vertex. -/
theorem vertexShrink_zero (ε : ℝ) (p : ℝ × ℝ × ℝ) : vertexShrink ε 0 p = p := by
  simp [vertexShrink, pullAcross, pullHeight, flattenFactor, gatherFactor, flattenTime, lowerTime,
    gatherTime, smoothTransition.zero_of_nonpos]

/-- At the time `0` nothing moves, in the chart of an edge. -/
theorem bandShrink_zero (ε : ℝ) (q : ℝ × ℝ × ℝ) : bandShrink ε 0 q = q := by
  simp [bandShrink, flattenFactor, gatherFactor, flattenTime, gatherTime,
    smoothTransition.zero_of_nonpos]

/-- The three stages are finished at the time `1`. -/
theorem shrinkTimes_one (ε : ℝ) :
    flattenFactor ε 1 = ε ∧ lowerTime 1 = 1 ∧ gatherFactor ε 1 = ε := by
  simp only [flattenFactor, gatherFactor, flattenTime, lowerTime, gatherTime]
  rw [smoothTransition.one_of_one_le (by norm_num), smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by norm_num)]
  norm_num

/-- The centre function lies between `-1` and `1`. -/
theorem legCentre_mem (x : ℝ) : legCentre x ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := smoothTransition.nonneg (4 * (x + 5 / 8))
  have h₂ := smoothTransition.le_one (4 * (x + 5 / 8))
  have h₃ := smoothTransition.nonneg (4 * (x - 3 / 8))
  have h₄ := smoothTransition.le_one (4 * (x - 3 / 8))
  constructor <;> simp only [legCentre] <;> linarith

/-- The centre function is monotone. -/
theorem monotone_legCentre : Monotone legCentre := fun a b h => by
  have h₁ := smoothTransition.monotone (show 4 * (a + 5 / 8) ≤ 4 * (b + 5 / 8) by linarith)
  have h₂ := smoothTransition.monotone (show 4 * (a - 3 / 8) ≤ 4 * (b - 3 / 8) by linarith)
  simp only [legCentre]
  linarith

/-- Near a leg the centre function is its position. -/
theorem legCentre_eq {c x : ℝ} (hc : c = 1 ∨ c = 0 ∨ c = -1) (hx : |x - c| ≤ 3 / 8) :
    legCentre x = c := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rcases hc with rfl | rfl | rfl <;> rw [legCentre]
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

/-- Near a leg the third stage shrinks the distance from it. -/
theorem pullAcross_near {c x : ℝ} (hc : c = 1 ∨ c = 0 ∨ c = -1) (hx : |x - c| ≤ 3 / 8) (ε t : ℝ) :
    pullAcross ε t x = c + gatherFactor ε t * (x - c) := by
  rw [pullAcross, legCentre_eq hc hx]
  ring

/-- The third stage keeps each centred interval that contains the legs. -/
theorem pullAcross_mem {ε a x : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (ha : 1 ≤ a) (hx : x ∈ Ioo (-a) a)
    (t : ℝ) : pullAcross ε t x ∈ Ioo (-a) a := by
  obtain ⟨hc₁, hc₂⟩ := legCentre_mem x
  obtain ⟨hk₁, hk₂⟩ := gatherFactor_mem hε t
  have hk := gatherFactor_pos h₀ hε t
  constructor <;> rw [pullAcross] <;>
    nlinarith [mul_lt_mul_of_pos_left hx.1 hk, mul_lt_mul_of_pos_left hx.2 hk,
      mul_le_mul_of_nonneg_left hc₁ (sub_nonneg.2 hk₂),
      mul_le_mul_of_nonneg_left hc₂ (sub_nonneg.2 hk₂),
      mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hk₂)]

/-- The third stage ends inside `(-3 / 2, 3 / 2)`. -/
theorem pullAcross_one_mem {ε x : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1 / 2) (hx : x ∈ Ioo (-2 : ℝ) 2) :
    pullAcross ε 1 x ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by
  obtain ⟨hc₁, hc₂⟩ := legCentre_mem x
  constructor <;> rw [pullAcross, (shrinkTimes_one ε).2.2] <;>
    nlinarith [mul_lt_mul_of_pos_left hx.1 h₀, mul_lt_mul_of_pos_left hx.2 h₀,
      mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ 1 - ε by linarith),
      mul_le_mul_of_nonneg_left hc₂ (show 0 ≤ 1 - ε by linarith)]

/-- The third stage is strictly increasing. -/
theorem strictMono_pullAcross {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    StrictMono (pullAcross ε t) := fun a b h => by
  have h₁ := mul_lt_mul_of_pos_left h (gatherFactor_pos h₀ hε t)
  have h₂ := mul_le_mul_of_nonneg_left (monotone_legCentre h.le)
    (sub_nonneg.2 (gatherFactor_mem hε t).2)
  simp only [pullAcross]
  linarith

/-- The centre function is smooth. -/
theorem contDiff_legCentre {n : ℕ∞} : ContDiff ℝ n legCentre :=
  (contDiff_const.add (smoothTransition.contDiff.comp (by fun_prop))).add
    (smoothTransition.contDiff.comp (by fun_prop))

/-- The third stage has a positive derivative. -/
theorem hasDerivAt_pullAcross {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t x : ℝ) :
    ∃ a, 0 < a ∧ HasDerivAt (pullAcross ε t) a x := by
  refine ⟨gatherFactor ε t + (1 - gatherFactor ε t) * deriv legCentre x,
    add_pos_of_pos_of_nonneg (gatherFactor_pos h₀ hε t)
      (mul_nonneg (sub_nonneg.2 (gatherFactor_mem hε t).2) monotone_legCentre.deriv_nonneg), ?_⟩
  have h := ((hasDerivAt_id x).const_mul (gatherFactor ε t)).add
    (((contDiff_legCentre (n := 1)).differentiable (by simp) x).hasDerivAt.const_mul
      (1 - gatherFactor ε t))
  rw [mul_one] at h
  exact h

/-- The weight lies between `0` and `1`. -/
theorem columnWeight_mem (x : ℝ) : columnWeight x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (smoothTransition.nonneg _), mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _)
      (smoothTransition.nonneg _) (smoothTransition.le_one _)) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

/-- The weight vanishes in the column of a leg. -/
theorem columnWeight_eq_zero {c x : ℝ} (hc : c = 1 ∨ c = 0 ∨ c = -1) (hx : |x - c| ≤ 1 / 4) :
    columnWeight x = 0 := by
  have h : ((x - c) ^ 2 - 1 / 16) * (256 / 9) ≤ 0 := by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    nlinarith
  rcases hc with rfl | rfl | rfl
  · rw [columnWeight, smoothTransition.zero_of_nonpos h]
    ring
  · rw [sub_zero] at h
    rw [columnWeight, smoothTransition.zero_of_nonpos h]
    ring
  · rw [sub_neg_eq_add] at h
    rw [columnWeight, smoothTransition.zero_of_nonpos h]
    ring

/-- Where the weight is not `1` a leg is nearer than `5 / 16`. -/
theorem exists_leg_of_columnWeight_ne_one {x : ℝ} (h : columnWeight x ≠ 1) :
    ∃ c : ℝ, (c = 1 ∨ c = 0 ∨ c = -1) ∧ |x - c| < 5 / 16 := by
  by_contra hno
  push Not at hno
  refine h ?_
  have key : ∀ c : ℝ, (c = 1 ∨ c = 0 ∨ c = -1) →
      smoothTransition (((x - c) ^ 2 - 1 / 16) * (256 / 9)) = 1 := fun c hc => by
    refine smoothTransition.one_of_one_le ?_
    have := pow_le_pow_left₀ (by norm_num) (hno c hc) 2
    rw [sq_abs] at this
    nlinarith
  have h₀ := key 0 (Or.inr (Or.inl rfl))
  have h₁ := key (-1) (Or.inr (Or.inr rfl))
  rw [sub_zero] at h₀
  rw [sub_neg_eq_add] at h₁
  rw [columnWeight, key 1 (Or.inl rfl), h₀, h₁]
  norm_num

/-- The derivative of `exp (-1 / x)` continued by zero is non-negative and less than `2 / 3`,
and zero left of zero. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    ∃ a, 0 ≤ a ∧ a < 2 / 3 ∧ (x ≤ 0 → a = 0) ∧ HasDerivAt expNegInvGlue a x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  refine ⟨_, mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x), ?_, fun hx => ?_, h⟩
  · rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx]
      norm_num
    · rw [expNegInvGlue, if_neg hx.not_ge, mul_comm]
      refine (exp_neg_mul_sq_le (inv_pos.2 hx).le).trans_lt ?_
      rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos 2)]
      have h1 := exp_one_gt_d9
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]

/-- The second stage has a positive derivative in the coordinate that it moves. -/
theorem hasDerivAt_pullHeight (t x y : ℝ) :
    ∃ b, 0 < b ∧ HasDerivAt (pullHeight t x) b y := by
  obtain ⟨a, ha₀, ha₁, ha, hda⟩ := hasDerivAt_expNegInvGlue (-y)
  obtain ⟨b, hb₀, hb₁, hb, hdb⟩ := hasDerivAt_expNegInvGlue y
  have hd := (hasDerivAt_id y).add (((hda.comp y (hasDerivAt_neg y)).sub
    (hdb.const_mul (columnWeight x))).const_mul (lowerTime t * (3 / 2)))
  refine ⟨_, ?_, hd⟩
  have hs := smoothTransition.le_one (3 * t - 1)
  have hs₀ := smoothTransition.nonneg (3 * t - 1)
  obtain ⟨hl₀, hl₁⟩ := columnWeight_mem x
  simp only [lowerTime]
  rcases le_or_gt y 0 with hy | hy
  · rw [hb hy]
    nlinarith [mul_le_mul_of_nonneg_right hs ha₀]
  · rw [ha (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg hl₀ hb₀),
      mul_le_mul_of_nonneg_right hl₁ hb₀]

/-- The second stage is strictly increasing in the coordinate that it moves. -/
theorem strictMono_pullHeight (t x : ℝ) : StrictMono (pullHeight t x) :=
  strictMono_of_deriv_pos fun y => by
    obtain ⟨b, hb, h⟩ := hasDerivAt_pullHeight t x y
    rwa [h.deriv]

/-- The second stage does not cross zero and moves towards it. -/
theorem pullHeight_bounds (t x y : ℝ) :
    (y < 0 → y ≤ pullHeight t x y ∧ pullHeight t x y < 0) ∧
      (0 ≤ y → 0 ≤ pullHeight t x y ∧ pullHeight t x y ≤ y) := by
  have h0 : pullHeight t x 0 = 0 := by simp [pullHeight, expNegInvGlue.zero]
  have hs₀ := smoothTransition.nonneg (3 * t - 1)
  refine ⟨fun hy => ⟨?_, h0 ▸ strictMono_pullHeight t x hy⟩,
    fun hy => ⟨h0 ▸ (strictMono_pullHeight t x).monotone hy, ?_⟩⟩
  · rw [pullHeight, expNegInvGlue.zero_of_nonpos hy.le, mul_zero, sub_zero]
    have := mul_nonneg (mul_nonneg hs₀ (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (expNegInvGlue.nonneg (-y))
    simp only [lowerTime]
    linarith
  · rw [pullHeight, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy), zero_sub, mul_neg]
    have := mul_nonneg (mul_nonneg hs₀ (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (mul_nonneg (columnWeight_mem x).1 (expNegInvGlue.nonneg y))
    simp only [lowerTime]
    linarith

/-- In the column of a leg the second stage fixes the non-negative coordinates. -/
theorem pullHeight_eq_self {c x y : ℝ} (hc : c = 1 ∨ c = 0 ∨ c = -1)
    (hx : |x - c| ≤ 1 / 4) (hy : 0 ≤ y) (t : ℝ) : pullHeight t x y = y := by
  rw [pullHeight, columnWeight_eq_zero hc hx, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hy)]
  ring

/-- The second stage keeps each interval around zero. -/
theorem pullHeight_mem {x y b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hy : y ∈ Ioo (-b) b')
    (t : ℝ) : pullHeight t x y ∈ Ioo (-b) b' := by
  obtain ⟨hn, hp⟩ := pullHeight_bounds t x y
  rcases lt_or_ge y 0 with h | h
  · exact ⟨hy.1.trans_le (hn h).1, (hn h).2.trans_le hb'⟩
  · refine ⟨?_, (hp h).2.trans_lt hy.2⟩
    rcases hb.lt_or_eq with hb0 | rfl
    · exact lt_of_lt_of_le (by linarith) (hp h).1
    · rw [neg_zero] at hy ⊢
      have := strictMono_pullHeight t x hy.1
      rwa [pullHeight, expNegInvGlue.zero_of_nonpos (by simp),
        expNegInvGlue.zero_of_nonpos le_rfl, mul_zero, sub_zero, mul_zero, add_zero] at this

/-- The second stage ends above `-1 / 2`. -/
theorem neg_half_lt_pullHeight {x y : ℝ} (hy : -1 < y) :
    -(1 / 2) < pullHeight 1 x y := by
  refine lt_of_le_of_lt ?_ (strictMono_pullHeight 1 x hy)
  rw [pullHeight, (shrinkTimes_one 1).2.1,
    expNegInvGlue.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    mul_zero, sub_zero, neg_neg, expNegInvGlue, if_neg (by norm_num), inv_one, exp_neg]
  have h : (3 : ℝ)⁻¹ ≤ (exp 1)⁻¹ :=
    inv_anti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])
  linarith

/-- Outside the columns of the legs the second stage ends below `5 / 4`. -/
theorem pullHeight_lt_top {x y : ℝ} (hw : columnWeight x = 1) (hy : y < 2) :
    pullHeight 1 x y < 5 / 4 := by
  refine (strictMono_pullHeight 1 x hy).trans_le ?_
  rw [pullHeight, (shrinkTimes_one 1).2.1, hw, expNegInvGlue.zero_of_nonpos (by norm_num),
    expNegInvGlue, if_neg (by norm_num)]
  linarith [add_one_le_exp (-(2 : ℝ)⁻¹)]

/-- The compression of a vertex chart is injective. -/
theorem injective_vertexShrink {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    Function.Injective (vertexShrink ε t) := by
  intro p p' h
  simp only [vertexShrink, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hx := (strictMono_pullAcross h₀ hε t).injective h₁
  rw [← hx] at h₂
  exact Prod.ext hx (Prod.ext ((strictMono_pullHeight t p.1).injective h₂)
    (mul_left_cancel₀ (flattenFactor_pos h₀ hε t).ne' h₃))

/-- The compression of an edge chart is injective. -/
theorem injective_bandShrink {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ) :
    Function.Injective (bandShrink ε t) := by
  intro q q' h
  simp only [bandShrink, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (mul_left_cancel₀ (gatherFactor_pos h₀ hε t).ne' h.2.1)
    (mul_left_cancel₀ (flattenFactor_pos h₀ hε t).ne' h.2.2))

/-- The compression of a vertex chart is smooth in the time and the point. -/
theorem contDiff_vertexShrink (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => vertexShrink ε q.1 q.2 := by
  simp only [vertexShrink, pullAcross, pullHeight, flattenFactor, gatherFactor, flattenTime,
    lowerTime, gatherTime, legCentre, columnWeight]
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hE : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  fun_prop

/-- The compression of an edge chart is smooth in the time and the point. -/
theorem contDiff_bandShrink (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => bandShrink ε q.1 q.2 := by
  simp only [bandShrink, flattenFactor, gatherFactor, flattenTime, gatherTime]
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  fun_prop

/-- The compression of a vertex chart keeps the orientation. -/
theorem det3_fderiv_vertexShrink_pos {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ)
    (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (vertexShrink ε t) p (1, 0, 0)) (fderiv ℝ (vertexShrink ε t) p (0, 1, 0))
      (fderiv ℝ (vertexShrink ε t) p (0, 0, 1)) := by
  obtain ⟨a, ha, hA⟩ := hasDerivAt_pullAcross h₀ hε t p.1
  obtain ⟨b, hb, hB⟩ := hasDerivAt_pullHeight t p.1 p.2.1
  have hY : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => pullHeight t q.1 q.2.1) p :=
    ((((contDiff_vertexShrink ε).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p).snd).fst
  have h := (hA.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    (hY.hasFDerivAt.prodMk (((hasFDerivAt_snd (𝕜 := ℝ)).comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul (flattenFactor ε t)))
  set l := fderiv ℝ (fun q : ℝ × ℝ × ℝ => pullHeight t q.1 q.2.1) p
  have hl : l (0, 1, 0) = b := by
    have h1 : HasDerivAt (fun s : ℝ => ((p.1, s, p.2.2) : ℝ × ℝ × ℝ)) (0, 1, 0) p.2.1 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => pullHeight t q.1 q.2.1) l (p.1, p.2.1, p.2.2) :=
      hY.hasFDerivAt
    have h3 : HasDerivAt (pullHeight t p.1) (l (0, 1, 0)) p.2.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((p.1, s, p.2.2) : ℝ × ℝ × ℝ)) p.2.1 h2 h1
    exact h3.unique hB
  simp only [Function.comp_def] at h
  rw [show vertexShrink ε t = fun q => (pullAcross ε t q.1, pullHeight t q.1 q.2.1,
    flattenFactor ε t * q.2.2) from rfl, h.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', mul_zero,
    hl, zero_mul, sub_zero, sub_self, add_zero, gt_iff_lt]
  exact mul_pos ha (mul_pos hb (flattenFactor_pos h₀ hε t))

/-- The compression of an edge chart keeps the orientation. -/
theorem det3_fderiv_bandShrink_pos {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (t : ℝ)
    (q : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (bandShrink ε t) q (1, 0, 0)) (fderiv ℝ (bandShrink ε t) q (0, 1, 0))
      (fderiv ℝ (bandShrink ε t) q (0, 0, 1)) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((((hasFDerivAt_fst (𝕜 := ℝ)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).const_mul
      (gatherFactor ε t)).prodMk (((hasFDerivAt_snd (𝕜 := ℝ)).comp q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).const_mul (flattenFactor ε t)))
  simp only [Function.comp_def] at h
  rw [show bandShrink ε t = fun q => (q.1, gatherFactor ε t * q.2.1, flattenFactor ε t * q.2.2)
    from rfl, h.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
    sub_zero, one_mul, zero_mul, sub_self, add_zero, gt_iff_lt]
  exact mul_pos (gatherFactor_pos h₀ hε t) (flattenFactor_pos h₀ hε t)

end LatticeConjectures.Skein
