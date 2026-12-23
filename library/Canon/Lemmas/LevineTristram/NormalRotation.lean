/-
Quarter turns in the normal planes of an oriented surface in `ℝ³ × ℝ`.
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.LevineTristram.SpaceTime
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quarter turns about planes of `ℝ³ × ℝ`

For two vectors `a`, `b` of `ℝ³ × ℝ` the dual of their exterior product is a skew map with kernel
the plane of `a` and `b`; divided by the area it turns the orthogonal plane by a quarter turn,
and it depends on the oriented plane only.

## Main definitions

* `Knot.sqForm`: the inner product of `ℝ³ × ℝ`, as a bilinear form.
* `Knot.planeTurn a b`: the normalised turn about the plane of `a` and `b`.
-/

open scoped InnerProductSpace ContDiff

noncomputable section

namespace Knot

/-- The inner product of `ℝ³ × ℝ`. -/
def sqForm : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ _ ℝ) (ContinuousLinearMap.fst ℝ _ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ _ ℝ)
      (ContinuousLinearMap.snd ℝ _ ℝ)

/-- The value of the inner product of `ℝ³ × ℝ`. -/
theorem sqForm_apply (v w : SpaceTime) : sqForm v w = ⟪v.1, w.1⟫_ℝ + v.2 * w.2 := rfl

/-- The inner product of `ℝ³ × ℝ` is symmetric. -/
theorem sqForm_comm (v w : SpaceTime) : sqForm v w = sqForm w v := by
  rw [sqForm_apply, sqForm_apply, real_inner_comm, mul_comm]

/-- The inner product of `ℝ³ × ℝ` is positive definite. -/
theorem sqForm_pos {v : SpaceTime} (hv : v ≠ 0) : 0 < sqForm v v := by
  rw [sqForm_apply, real_inner_self_eq_norm_sq]
  by_contra h
  have h1 : ‖v.1‖ ^ 2 = 0 := le_antisymm (by nlinarith [mul_self_nonneg v.2]) (sq_nonneg _)
  have h2 : v.2 * v.2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖v.1‖]) (mul_self_nonneg _)
  exact hv (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    (mul_self_eq_zero.1 h2))

/-- The space part of the exterior product of `a` and `b`. -/
def spaceArea (a b : SpaceTime) : EuclideanSpace ℝ (Fin 3) := cross a.1 b.1

/-- The time part of the exterior product of `a` and `b`. -/
def timeArea (a b : SpaceTime) : EuclideanSpace ℝ (Fin 3) := a.2 • b.1 - b.2 • a.1

/-- The squared area of the parallelogram on `a` and `b`. -/
def areaSq (a b : SpaceTime) : ℝ :=
  ⟪spaceArea a b, spaceArea a b⟫_ℝ + ⟪timeArea a b, timeArea a b⟫_ℝ

/-- The dual of the exterior product of `a` and `b`, as a vector valued map. -/
def dualTurnFun (a b v : SpaceTime) : SpaceTime :=
  (cross v.1 (timeArea a b) - v.2 • spaceArea a b, ⟪spaceArea a b, v.1⟫_ℝ)

/-- The dual of the exterior product is additive. -/
theorem dualTurnFun_add (a b v w : SpaceTime) :
    dualTurnFun a b (v + w) = dualTurnFun a b v + dualTurnFun a b w := by
  refine Prod.ext ?_ (by simp [dualTurnFun, inner_add_right])
  ext i
  fin_cases i <;> simp [dualTurnFun, cross, timeArea, spaceArea] <;> ring

/-- The dual of the exterior product is homogeneous. -/
theorem dualTurnFun_smul (a b : SpaceTime) (r : ℝ) (v : SpaceTime) :
    dualTurnFun a b (r • v) = r • dualTurnFun a b v := by
  refine Prod.ext ?_ (by simp [dualTurnFun, real_inner_smul_right])
  ext i
  fin_cases i <;> simp [dualTurnFun, cross, timeArea, spaceArea] <;> ring

/-- The dual of the exterior product of `a` and `b`. -/
def dualTurn (a b : SpaceTime) : SpaceTime →L[ℝ] SpaceTime :=
  LinearMap.toContinuousLinearMap
    { toFun := dualTurnFun a b
      map_add' := dualTurnFun_add a b
      map_smul' := dualTurnFun_smul a b }

/-- The value of the dual of the exterior product. -/
theorem dualTurn_apply (a b v : SpaceTime) : dualTurn a b v = dualTurnFun a b v := rfl

/-- The quarter turn about the plane of `a` and `b`. -/
def planeTurn (a b : SpaceTime) : SpaceTime →L[ℝ] SpaceTime := (√(areaSq a b))⁻¹ • dualTurn a b

/-- The squared area is the Gram determinant. -/
theorem areaSq_eq (a b : SpaceTime) :
    areaSq a b = sqForm a a * sqForm b b - sqForm a b ^ 2 := by
  simp only [areaSq, sqForm_apply, inner_eq_three]
  simp [spaceArea, timeArea, cross]
  ring

/-- Independent vectors span a positive area. -/
theorem areaSq_pos {a b : SpaceTime} (h : ∀ x y : ℝ, x • a + y • b = 0 → x = 0 ∧ y = 0) :
    0 < areaSq a b := by
  rw [areaSq_eq]
  set r := sqForm a b
  have ha : a ≠ 0 := fun ha => one_ne_zero (h 1 0 (by simp [ha])).1
  have hA := sqForm_pos ha
  have hw : sqForm a a • b - r • a ≠ 0 := fun h0 => hA.ne' (h (-r) (sqForm a a) (by
    rw [neg_smul, neg_add_eq_sub]
    exact h0)).2
  have h2 := sqForm_pos hw
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    sqForm_comm b a] at h2
  by_contra hle
  push Not at hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hle]

/-- The turn about a plane kills its first vector. -/
theorem planeTurn_apply_left (a b : SpaceTime) : planeTurn a b a = 0 := by
  have h : dualTurn a b a = 0 := by
    rw [dualTurn_apply]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [dualTurnFun, cross, timeArea, spaceArea] <;> ring
    · simp [dualTurnFun, spaceArea, inner_cross_left]
  rw [planeTurn, smul_apply, h, smul_zero]

/-- The turn about a plane kills its second vector. -/
theorem planeTurn_apply_right (a b : SpaceTime) : planeTurn a b b = 0 := by
  have h : dualTurn a b b = 0 := by
    rw [dualTurn_apply]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [dualTurnFun, cross, timeArea, spaceArea] <;> ring
    · simp [dualTurnFun, spaceArea, inner_cross_right]
  rw [planeTurn, smul_apply, h, smul_zero]

/-- The turn about a plane is skew. -/
theorem sqForm_planeTurn (a b v w : SpaceTime) :
    sqForm (planeTurn a b v) w = -sqForm v (planeTurn a b w) := by
  simp only [planeTurn, smul_apply, map_smul, smul_apply,
    smul_eq_mul, dualTurn_apply, sqForm_apply, inner_eq_three]
  simp [dualTurnFun, spaceArea, timeArea, cross, inner_eq_three]
  ring

/-- On the orthogonal plane the turn about a plane squares to `-1`. -/
theorem planeTurn_planeTurn {a b v : SpaceTime} (hab : 0 < areaSq a b) (ha : sqForm a v = 0)
    (hb : sqForm b v = 0) : planeTurn a b (planeTurn a b v) = -v := by
  have key : dualTurn a b (dualTurn a b v) = -(areaSq a b • v) +
      (sqForm b b * sqForm a v - sqForm a b * sqForm b v) • a +
      (sqForm a a * sqForm b v - sqForm a b * sqForm a v) • b := by
    simp only [dualTurn_apply, dualTurnFun, areaSq, sqForm_apply, inner_eq_three, spaceArea,
      timeArea]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [cross] <;> ring
    · simp [cross]
      ring
  rw [ha, hb] at key
  simp only [mul_zero, sub_zero, zero_smul, add_zero] at key
  rw [planeTurn, smul_apply, smul_apply, map_smul,
    key, smul_smul, ← mul_inv, Real.mul_self_sqrt hab.le, smul_neg, smul_smul,
    inv_mul_cancel₀ hab.ne', one_smul]

/-- A positive change of the spanning pair does not change the turn. -/
theorem planeTurn_comb (a b : SpaceTime) {p q r s : ℝ} (h : 0 < p * s - q * r) :
    planeTurn (p • a + r • b) (q • a + s • b) = planeTurn a b := by
  have hs : spaceArea (p • a + r • b) (q • a + s • b) = (p * s - q * r) • spaceArea a b := by
    ext i
    fin_cases i <;> simp [spaceArea, cross] <;> ring
  have ht : timeArea (p • a + r • b) (q • a + s • b) = (p * s - q * r) • timeArea a b := by
    ext i
    fin_cases i <;> simp [timeArea] <;> ring
  have hd : dualTurn (p • a + r • b) (q • a + s • b) = (p * s - q * r) • dualTurn a b := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [smul_apply, dualTurn_apply, dualTurn_apply, dualTurnFun, dualTurnFun,
      hs, ht]
    refine Prod.ext ?_ (by simp [real_inner_smul_left])
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have harea : areaSq (p • a + r • b) (q • a + s • b) = (p * s - q * r) ^ 2 * areaSq a b := by
    simp only [areaSq, hs, ht, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [planeTurn, planeTurn, hd, harea, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ h.ne', one_mul]

/-- The turn depends smoothly on a pair of independent vectors. -/
theorem contDiffAt_planeTurn {a b : SpaceTime} (h : 0 < areaSq a b) :
    ContDiffAt ℝ ∞ (fun z : SpaceTime × SpaceTime => planeTurn z.1 z.2) (a, b) := by
  have hcross : ∀ {f g : SpaceTime × SpaceTime → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun z => cross (f z) (g z) := fun hf hg => by
    have hf' := contDiff_euclidean.1 hf
    have hg' := contDiff_euclidean.1 hg
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
    · exact ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
    · exact ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))
  have hs : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => spaceArea z.1 z.2 :=
    hcross (contDiff_fst.comp contDiff_fst) (contDiff_fst.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => timeArea z.1 z.2 :=
    (((contDiff_snd.comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).sub
      ((contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_fst)))
  have hdual : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => dualTurn z.1 z.2 := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    simp only [dualTurn_apply, dualTurnFun]
    exact ((hcross (f := fun _ => v.1) contDiff_const ht).sub (hs.const_smul v.2)).prodMk
      (hs.inner ℝ (g := fun _ => v.1) contDiff_const)
  have ha : ContDiff ℝ ∞ fun z : SpaceTime × SpaceTime => areaSq z.1 z.2 :=
    (hs.inner ℝ hs).add (ht.inner ℝ ht)
  have hsq : ContDiffAt ℝ ∞ (fun z : SpaceTime × SpaceTime => √(areaSq z.1 z.2)) (a, b) :=
    (ha.contDiffAt (x := (a, b))).sqrt h.ne'
  have hinv : ContDiffAt ℝ ∞ (fun z : SpaceTime × SpaceTime => (√(areaSq z.1 z.2))⁻¹) (a, b) :=
    hsq.inv (Real.sqrt_ne_zero'.2 h)
  simp only [planeTurn]
  exact hinv.smul (hdual.contDiffAt (x := (a, b)))

end Knot
