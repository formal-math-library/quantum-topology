/-
The standard handle near the circles of the neck, and the diffeomorphism straightening the barrel.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.NeckBall
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A window about the neck

In the coordinates of the neck the handle is a cylinder also slightly past the closed ball.  The
long barrel becomes this cylinder under a diffeomorphism which stretches the directions across
the axis and fixes the slab `|x₀| ≤ 4/5`, where it has the identity as differential.

## Main definitions and results

* `Lasagna.StandardHandle.invert_neckMap_mem_carrier_iff_of_sq_le`: the cylinder.
* `Lasagna.StandardHandle.straighten`: the diffeomorphism.
* `Lasagna.StandardHandle.straighten_cylinder_iff`: it takes the barrel to the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.StandardHandle

open Lasagna.TubeNeck (bulge profile barrel)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The thickened axis stays away from the spot. -/
theorem lt_norm_neckMap_sub_spot_of_sq_le {x : E4} (hx : x 1 ^ 2 + x 2 ^ 2 ≤ 1) :
    1 / 10 < ‖neckMap x - spot‖ := by
  have h := radial_neckMap_le hx
  have h0 : |neckMap x 0| ≤ 37 / 20 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    unfold radial at h
    nlinarith [sq_nonneg (neckMap x 1)]
  have h1 : |(neckMap x - spot) 0| ≤ ‖neckMap x - spot‖ :=
    PiLp.norm_apply_le (neckMap x - spot) 0
  rw [PiLp.sub_apply, spot_apply.1] at h1
  linarith [neg_abs_le (neckMap x 0 - 2), (abs_le.1 h0).2]

/-- **The handle about the neck** is a cylinder. -/
theorem invert_neckMap_mem_carrier_iff_of_sq_le {x : E4} (hx : x 1 ^ 2 + x 2 ^ 2 ≤ 1) :
    invert (neckMap x) ∈ carrier ↔ x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = 9 / 25 := by
  obtain ⟨e, e2, e3⟩ := neckMap_apply x
  obtain ⟨hi, -⟩ := innerSq_bounds (abs_height_lt_one (x 0)).le
  have hfar := lt_norm_neckMap_sub_spot_of_sq_le hx
  have hs : neckMap x ≠ spot := ne_spot_of_far hfar.le
  have hr := radial_neckMap_le hx
  have hw := one_le_halfWidth (abs_height_lt_one (x 0)).le
  have hn : ‖invert (neckMap x)‖ ≤ 1 := by
    rw [norm_invert]
    exact inv_le_one_of_one_le₀ (by linarith)
  have key : |radial (neckMap x) - 4| = halfWidth (height (x 0)) ↔
      x 1 ^ 2 + x 2 ^ 2 = 9 / 25 := by
    rw [abs_of_nonpos (by linarith), neg_sub, e, squash_sq,
      show halfWidth (height (x 0)) = 4 - innerSq (height (x 0)) by unfold innerSq; ring,
      sub_right_inj, mul_eq_left₀ (by linarith : innerSq (height (x 0)) ≠ 0),
      div_eq_one_iff_eq (by positivity)]
    constructor <;> intro h <;> linarith
  rw [mem_carrier_iff, uninvert_invert hs, mem_torusSet_iff, e2, e3, key]
  simp only [(abs_height_lt_one (x 0)).le, (abs_height_lt_one (x 0)).ne, false_and, or_false,
    true_and]
  exact ⟨fun h => h.2.2, fun h => ⟨invert_ne_zero hs, hn, h⟩⟩

/-- The profile of the long barrel, kept positive. -/
def shoulder (t : ℝ) : ℝ :=
  9 / 25 - (9 / 25 - profile (4 / 5) t) * Real.smoothTransition ((36 / 25 - t ^ 2) * (25 / 11))

theorem shoulder_eq {t : ℝ} (ht : |t| ≤ 1) : shoulder t = profile (4 / 5) t := by
  have h1 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  rw [shoulder, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem shoulder_le (t : ℝ) : shoulder t ≤ 9 / 25 := by
  have := TubeNeck.profile_le (4 / 5) t
  have h := mul_nonneg (show (0 : ℝ) ≤ 9 / 25 - profile (4 / 5) t by linarith)
    (Real.smoothTransition.nonneg ((36 / 25 - t ^ 2) * (25 / 11)))
  rw [shoulder]
  linarith

theorem shoulder_pos (t : ℝ) : 0 < shoulder t := by
  have h1 := Real.smoothTransition.le_one ((36 / 25 - t ^ 2) * (25 / 11))
  have h0 := Real.smoothTransition.nonneg ((36 / 25 - t ^ 2) * (25 / 11))
  have hle := TubeNeck.profile_le (4 / 5) t
  rw [shoulder]
  rcases le_or_gt (36 / 25) (t ^ 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have hp : 0 < profile (4 / 5) t := by
      refine TubeNeck.profile_pos (by norm_num) (lt_of_lt_of_le (b := 6 / 5) ?_ (by norm_num))
      exact abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    nlinarith

theorem contDiff_shoulder : ContDiff ℝ ∞ shoulder :=
  contDiff_const.sub ((contDiff_const.sub (TubeNeck.contDiff_profile _)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)))

/-- The factor across the axis which straightens the long barrel. -/
def stretch (t : ℝ) : ℝ := √(9 / 25 / shoulder t)

theorem stretch_pos (t : ℝ) : 0 < stretch t :=
  Real.sqrt_pos.2 (div_pos (by norm_num) (shoulder_pos t))

theorem one_le_stretch (t : ℝ) : 1 ≤ stretch t :=
  Real.one_le_sqrt.2 ((one_le_div (shoulder_pos t)).2 (shoulder_le t))

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  (contDiff_const.div contDiff_shoulder fun t => (shoulder_pos t).ne').sqrt
    fun t => (div_pos (by norm_num) (shoulder_pos t)).ne'

theorem stretch_of_abs_le {t : ℝ} (ht : |t| ≤ 4 / 5) : stretch t = 1 := by
  rw [stretch, shoulder_eq (by linarith), TubeNeck.profile_of_abs_le (by norm_num) ht,
    div_self (by norm_num), Real.sqrt_one]

theorem deriv_stretch_of_abs_le {t : ℝ} (ht : |t| ≤ 4 / 5) : deriv stretch t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [stretch_of_abs_le ht]
    exact one_le_stretch s)

/-- The stretch across the axis. -/
def straightenMap (x : E4) : E4 := !₂[x 0, stretch (x 0) * x 1, stretch (x 0) * x 2, x 3]

/-- The stretch undone. -/
def bendMap (x : E4) : E4 := !₂[x 0, x 1 / stretch (x 0), x 2 / stretch (x 0), x 3]

theorem straightenMap_apply (x : E4) : straightenMap x 0 = x 0 ∧
    straightenMap x 1 = stretch (x 0) * x 1 ∧ straightenMap x 2 = stretch (x 0) * x 2 ∧
    straightenMap x 3 = x 3 := by
  simp [straightenMap]

theorem contDiff_straightenMap : ContDiff ℝ ∞ straightenMap := by
  have h := contDiff_stretch.comp (contDiff_coord 0)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [straightenMap] using contDiff_coord 0
  · simpa [straightenMap] using h.mul (contDiff_coord 1)
  · simpa [straightenMap] using h.mul (contDiff_coord 2)
  · simpa [straightenMap] using contDiff_coord 3

theorem contDiff_bendMap : ContDiff ℝ ∞ bendMap := by
  have h : ContDiff ℝ ∞ fun x : E4 => stretch (x 0) := contDiff_stretch.comp (contDiff_coord 0)
  have hne : ∀ x : E4, stretch (x 0) ≠ 0 := fun x => (stretch_pos _).ne'
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [bendMap] using contDiff_coord 0
  · simpa [bendMap, Pi.div_def] using (contDiff_coord 1).div h hne
  · simpa [bendMap, Pi.div_def] using (contDiff_coord 2).div h hne
  · simpa [bendMap] using contDiff_coord 3

/-- **The straightening diffeomorphism.** -/
def straighten : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 where
  toFun := straightenMap
  invFun := bendMap
  left_inv x := by
    have := (stretch_pos (x 0)).ne'
    ext i
    fin_cases i <;> simp [straightenMap, bendMap, this]
  right_inv x := by
    have := (stretch_pos (x 0)).ne'
    ext i
    fin_cases i <;> simp [straightenMap, bendMap, mul_div_cancel₀ _ this]
  contMDiff_toFun := contDiff_straightenMap.contMDiff
  contMDiff_invFun := contDiff_bendMap.contMDiff

theorem straighten_of_abs_le {x : E4} (hx : |x 0| ≤ 4 / 5) : straighten x = x := by
  show straightenMap x = x
  ext i
  fin_cases i <;> simp [straightenMap, stretch_of_abs_le hx]

theorem straighten_apply (x : E4) : straighten x = straightenMap x := rfl

/-- In the slab the differential of the straightening is the identity. -/
theorem fderiv_straighten_of_abs_le {x : E4} (hx : |x 0| ≤ 4 / 5) (v : E4) :
    fderiv ℝ straighten x v = v := by
  rw [show (straighten : E4 → E4) = straightenMap from rfl]
  have hd := (contDiff_straightenMap.differentiable (by simp)) x
  have hp := fun i : Fin 4 => (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hs : HasFDerivAt (fun y : E4 => stretch (y 0)) (0 : E4 →L[ℝ] ℝ) x := by
    have h := ((contDiff_stretch.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x
      (hp 0)
    rw [deriv_stretch_of_abs_le hx, zero_smul] at h
    exact h
  have key : HasFDerivAt straightenMap (ContinuousLinearMap.id ℝ E4) x := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (hp 0).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [straightenMap]
    · refine ((hs.mul (hp 1)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [straightenMap])
      ext w
      simp [stretch_of_abs_le hx]
    · refine ((hs.mul (hp 2)).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [straightenMap])
      ext w
      simp [stretch_of_abs_le hx]
    · refine (hp 3).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [straightenMap]
  rw [key.fderiv]
  rfl

/-- **The straightened long barrel is the cylinder.** -/
theorem straighten_cylinder_iff {x : E4} (hx : |x 0| ≤ 1) :
    straighten x 3 = 0 ∧ straighten x 1 ^ 2 + straighten x 2 ^ 2 = 9 / 25 ↔
      x ∈ barrel (4 / 5) := by
  obtain ⟨-, e1, e2, e3⟩ := straightenMap_apply x
  rw [straighten_apply, e1, e2, e3]
  have hp := shoulder_pos (x 0)
  have hs : stretch (x 0) ^ 2 = 9 / 25 / shoulder (x 0) := Real.sq_sqrt (by positivity)
  refine and_congr_right fun _ => ?_
  rw [← shoulder_eq hx, mul_pow, mul_pow, ← mul_add, hs]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- The straightened points of the long barrel in the open ball are those of the tube. -/
theorem norm_straighten_lt_one_iff {x : E4} (hb : x ∈ barrel (4 / 5)) (hx : |x 0| ≤ 1) :
    ‖straighten x‖ < 1 ↔ |x 0| < 4 / 5 := by
  obtain ⟨h3, h⟩ := (straighten_cylinder_iff hx).2 hb
  have e0 : straighten x 0 = x 0 := by rw [straighten_apply]; exact (straightenMap_apply x).1
  have hn : ‖straighten x‖ ^ 2 = x 0 ^ 2 + 9 / 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, h3, e0]
    linarith
  rw [← sq_abs (x 0)] at hn
  have := norm_nonneg (straighten x)
  have := abs_nonneg (x 0)
  constructor <;> intro <;> nlinarith

end Lasagna.StandardHandle

end
