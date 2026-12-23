/-
A 2-handle that cancels the standard 1-handle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Body
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CancelFar
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CancelGerm
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellTube
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ModelFoot
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RayMap
import Canon.Lemmas.Skein.DiscBoundary

/-!
# The standard cancelling pair

The half-space of dimension four arises from the half-space with the standard 1-handle by attaching
a 2-handle that runs once through the 1-handle.  Off the segment of the axis between the feet, the
half-space is the standard half tube seen from infinity, a part of the product of the line and
`ℝ³₊`, and the gluing of the feet is the translation by `1`.  So it is wound round the cocore of the
2-handle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.cocoreRadius`: the radius of the cocore, a half-sphere.
* `FurtherNotions.RelativeHandlebody.unroll`: the half-space off the feet and the segment is wound round
  the cocore.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_cancelModel`: the standard cancelling pair.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The half tube seen from infinity -/

/-- The denominator in `halfInvert_modelTube_eq`. -/
def outerDen (u : ℝ) (Y : EuclideanHalfSpace 3) : ℝ :=
  (u - 1) ^ 2 + ‖Y.1‖ ^ 2 * (u + 1) ^ 2

/-- The inverted half tube in the coordinates along the axis and beside it. -/
theorem halfInvert_modelTube_eq (s : ℝ) (Y : EuclideanHalfSpace 3) :
    halfInvert (modelTube s Y) =
      beside ((1 + ‖Y.1‖ ^ 2) * ((16 ^ s / 4) ^ 2 - 1) / outerDen (16 ^ s / 4) Y)
        ⟨(4 * (16 ^ s / 4) / outerDen (16 ^ s / 4) Y) • Y.1,
          mul_nonneg (div_nonneg (by positivity) (by unfold outerDen; positivity)) Y.2⟩ := by
  have hu : (0 : ℝ) < 16 ^ s / 4 := by positivity
  set u : ℝ := 16 ^ s / 4
  have hD : 0 < (u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2 := by positivity
  have h1 : ‖(modelTube s Y).1‖ ^ 2 =
      outerDen u Y / ((u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2) := by
    show ‖(beside _ _).1‖ ^ 2 = _
    rw [norm_sq_beside, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, outerDen]
    show (_ / ((u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2)) ^ 2 +
      (4 * u / ((u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2)) ^ 2 * ‖Y.1‖ ^ 2 = _
    field_simp
    ring
  have h2 (a : ℝ) : ((u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2) / outerDen u Y *
      (a / ((u + 1) ^ 2 + ‖Y.1‖ ^ 2 * (u - 1) ^ 2)) = a / outerDen u Y := by
    rw [div_mul_div_comm, mul_comm _ a, mul_div_mul_right _ _ hD.ne']
  refine Subtype.ext ?_
  rw [val_halfInvert, h1, inv_div]
  ext i
  fin_cases i
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * Y.1 0) (h2 _))
  · exact h2 _
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * Y.1 1) (h2 _))
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * Y.1 2) (h2 _))

/-- The distance of a point from the centre of a foot, in the scale of the foot and in terms of the
coordinates along the axis and beside it. -/
theorem norm_sq_of_modelFoot_eq {b : Bool} {v : EuclideanHalfSpace 4} {t : ℝ}
    {y : EuclideanHalfSpace 3} (h : modelFoot b v = beside t y) :
    ‖v.1‖ ^ 2 = (17 / 8 - 15 / 8 * ((if b then 1 else -1) * t)) ^ 2 + (15 / 8) ^ 2 * ‖y.1‖ ^ 2 := by
  have h0 : 8 / 15 * v.1 0 = y.1 0 := congrArg (fun x => x.1 0) h
  have h1 : (if b then 1 else -1) * (17 / 15 - 8 / 15 * v.1 1) = t := congrArg (fun x => x.1 1) h
  have h2 : 8 / 15 * v.1 2 = y.1 1 := congrArg (fun x => x.1 2) h
  have h3 : 8 / 15 * v.1 3 = y.1 2 := congrArg (fun x => x.1 3) h
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_three, ← h0, ← h1, ← h2, ← h3]
  cases b <;> simp <;> ring

/-- The distance of a point of the inverted half tube from the centre of the first foot. -/
theorem norm_sq_foot_false {s : ℝ} {Y : EuclideanHalfSpace 3} (hD : outerDen (16 ^ s / 4) Y ≠ 0)
    {v : EuclideanHalfSpace 4} (h : modelFoot false v = halfInvert (modelTube s Y)) :
    16 * outerDen (16 ^ s / 4) Y * ‖v.1‖ ^ 2 = outerDen (16 * (16 ^ s / 4)) Y := by
  rw [halfInvert_modelTube_eq] at h
  rw [norm_sq_of_modelFoot_eq h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Bool.false_eq_true, if_false]
  field_simp
  simp only [outerDen]
  ring

/-- The distance of a point of the inverted half tube from the centre of the second foot. -/
theorem norm_sq_foot_true {s : ℝ} {Y : EuclideanHalfSpace 3} (hD : outerDen (16 ^ s / 4) Y ≠ 0)
    {v : EuclideanHalfSpace 4} (h : modelFoot true v = halfInvert (modelTube s Y)) :
    outerDen (16 ^ s / 4) Y * ‖v.1‖ ^ 2 = 16 * outerDen (16 ^ s / 4 / 16) Y := by
  rw [halfInvert_modelTube_eq] at h
  rw [norm_sq_of_modelFoot_eq h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [if_true]
  field_simp
  simp only [outerDen]
  ring

/-- The gluing of the feet is the translation by `1` along the inverted tube. -/
theorem modelFoot_true_halfInvert {s : ℝ} {Y : EuclideanHalfSpace 3}
    (hD : outerDen (16 ^ s / 4) Y ≠ 0) {v : EuclideanHalfSpace 4} (hv : v.1 ≠ 0)
    (h : modelFoot false v = halfInvert (modelTube s Y)) :
    modelFoot true (halfInvert v) = halfInvert (modelTube (s + 1) Y) := by
  have h4 := norm_sq_foot_false hD h
  have hu : (16 : ℝ) ^ (s + 1) / 4 = 16 * (16 ^ s / 4) := by
    rw [Real.rpow_add_one (by norm_num)]
    ring
  have hN : ‖v.1‖ ^ 2 ≠ 0 := by positivity
  have hD' : outerDen (16 * (16 ^ s / 4)) Y ≠ 0 := by
    rw [← h4]
    positivity
  have h5 : (‖v.1‖ ^ 2)⁻¹ = 16 * outerDen (16 ^ s / 4) Y / outerDen (16 * (16 ^ s / 4)) Y := by
    rw [← h4]
    field_simp
  have key (u q D D' : ℝ) (h : D = (u - 1) ^ 2 + q * (u + 1) ^ 2)
      (h' : D' = (16 * u - 1) ^ 2 + q * (16 * u + 1) ^ 2) (hD : D ≠ 0) (hD' : D' ≠ 0) :
      1 * (17 / 15 - 16 * D / D' * (17 / 15 + (1 + q) * (u ^ 2 - 1) / D)) =
        (1 + q) * ((16 * u) ^ 2 - 1) / D' := by
    field_simp
    rw [h, h']
    ring
  have e (s) := halfInvert_modelTube_eq s Y
  have e0 (s) : (halfInvert (modelTube s Y)).1 0 = 4 * (16 ^ s / 4) / outerDen (16 ^ s / 4) Y *
    Y.1 0 := congrArg (fun x => x.1 0) (e s)
  have e1 (s) : (halfInvert (modelTube s Y)).1 1 = (1 + ‖Y.1‖ ^ 2) * ((16 ^ s / 4) ^ 2 - 1) /
    outerDen (16 ^ s / 4) Y := congrArg (fun x => x.1 1) (e s)
  have e2 (s) : (halfInvert (modelTube s Y)).1 2 = 4 * (16 ^ s / 4) / outerDen (16 ^ s / 4) Y *
    Y.1 1 := congrArg (fun x => x.1 2) (e s)
  have e3 (s) : (halfInvert (modelTube s Y)).1 3 = 4 * (16 ^ s / 4) / outerDen (16 ^ s / 4) Y *
    Y.1 2 := congrArg (fun x => x.1 3) (e s)
  have h0 : 8 / 15 * v.1 0 = _ := (congrArg (fun x => x.1 0) h).trans (e0 s)
  have h1 : -1 * (17 / 15 - 8 / 15 * v.1 1) = _ := (congrArg (fun x => x.1 1) h).trans (e1 s)
  have h2 : 8 / 15 * v.1 2 = _ := (congrArg (fun x => x.1 2) h).trans (e2 s)
  have h3 : 8 / 15 * v.1 3 = _ := (congrArg (fun x => x.1 3) h).trans (e3 s)
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · show 8 / 15 * (halfInvert v).1 0 = (halfInvert (modelTube (s + 1) Y)).1 0
    rw [e0, hu, val_halfInvert, PiLp.smul_apply, smul_eq_mul, mul_left_comm, h0, h5]
    field_simp
  · show 1 * (17 / 15 - 8 / 15 * (halfInvert v).1 1) = (halfInvert (modelTube (s + 1) Y)).1 1
    rw [e1, hu, val_halfInvert, PiLp.smul_apply, smul_eq_mul, mul_left_comm, h5,
      show 8 / 15 * v.1 1 = 17 / 15 + -1 * (17 / 15 - 8 / 15 * v.1 1) by ring, h1]
    exact key _ _ _ _ rfl rfl hD hD'
  · show 8 / 15 * (halfInvert v).1 2 = (halfInvert (modelTube (s + 1) Y)).1 2
    rw [e2, hu, val_halfInvert, PiLp.smul_apply, smul_eq_mul, mul_left_comm, h2, h5]
    field_simp
  · show 8 / 15 * (halfInvert v).1 3 = (halfInvert (modelTube (s + 1) Y)).1 3
    rw [e3, hu, val_halfInvert, PiLp.smul_apply, smul_eq_mul, mul_left_comm, h3, h5]
    field_simp

/-- The denominator is positive for positive `u`, except at the point `Y = 0` for `u = 1`. -/
theorem outerDen_pos {u : ℝ} {Y : EuclideanHalfSpace 3} (hu : 0 < u) (h : u = 1 → Y.1 ≠ 0) :
    0 < outerDen u Y := by
  unfold outerDen
  rcases eq_or_ne u 1 with h1 | h1
  · have := norm_pos_iff.2 (h h1)
    positivity
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
    positivity

/-- The square root of `16` is `4`. -/
theorem sixteen_rpow_half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
  rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The number `16 ^ s / 4` is `1` exactly for `s = 1 / 2`. -/
theorem rpow_div_four_eq_one_iff {s : ℝ} : (16 : ℝ) ^ s / 4 = 1 ↔ s = 1 / 2 := by
  rw [div_eq_one_iff_eq (by norm_num), ← sixteen_rpow_half,
    Real.rpow_right_inj (by norm_num) (by norm_num)]

/-- The inversion takes the point `t` of the axis to the point `t⁻¹`. -/
theorem halfInvert_beside_zero (t : ℝ) :
    halfInvert (beside t ⟨0, le_rfl⟩) = beside t⁻¹ ⟨0, le_rfl⟩ := by
  refine Subtype.ext ?_
  rw [val_halfInvert, norm_sq_beside]
  ext i
  fin_cases i
  · exact mul_zero _
  · show (t ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2)⁻¹ * t = t⁻¹
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · simp
      field_simp
  · exact mul_zero _
  · exact mul_zero _

/-- The points off the half-balls and the segment are points of the inverted tube. -/
theorem exists_halfInvert_modelTube_eq {x : EuclideanHalfSpace 4} (hx : x ∉ dumbbell (1 / 2)) :
    ∃ s Y, halfInvert (modelTube s Y) = x ∧ -1 / 2 < s ∧ s < 3 / 2 ∧ (s = 1 / 2 → Y.1 ≠ 0) := by
  obtain ⟨s, Y, h⟩ := exists_modelTube_eq (x := halfInvert x) fun t ht h => hx (Or.inr ⟨t⁻¹,
    abs_le.1 (by rw [abs_inv]; exact inv_le_one_of_one_le₀ ht),
    by rw [← halfInvert_beside_zero, h, halfInvert_halfInvert]⟩)
  have hY : s = 1 / 2 → Y.1 ≠ 0 := fun hs hY => by
    have h1 : (16 : ℝ) ^ s / 4 = 1 := rpow_div_four_eq_one_iff.2 hs
    have h2 := halfInvert_modelTube_eq s Y
    rw [h, halfInvert_halfInvert] at h2
    refine hx (Or.inr ⟨0, by simp, ?_⟩)
    rw [h2]
    exact congrArg₂ beside (by rw [h1]; simp) (Subtype.ext (by simp [hY]))
  have hu : (0 : ℝ) < 16 ^ s / 4 := by positivity
  have hD := outerDen_pos hu fun h => hY (rpow_div_four_eq_one_iff.1 h)
  have h1 : halfInvert (modelTube s Y) = x := by rw [h, halfInvert_halfInvert]
  have h2 (b : Bool) : ∃ v, modelFoot b v = x ∧ 1 / 4 < ‖v.1‖ ^ 2 := by
    obtain ⟨v, hv⟩ := (modelFootDiffeomorph b).surjective x
    refine ⟨v, hv, ?_⟩
    by_contra h2
    exact hx (Or.inl ⟨b, v, by nlinarith [norm_nonneg v.1], hv⟩)
  refine ⟨s, Y, h1, ?_, ?_, hY⟩
  · obtain ⟨v, hv, hv'⟩ := h2 false
    have h3 := norm_sq_foot_false hD.ne' (hv.trans h1.symm)
    by_contra hs
    have h4 : (16 : ℝ) ^ s / 4 ≤ 1 / 16 := by
      have h5 := Real.rpow_le_rpow_of_exponent_le (x := 16) (by norm_num) (not_lt.1 hs)
      rw [neg_div, Real.rpow_neg (by norm_num), sixteen_rpow_half] at h5
      linarith
    have h5 := mul_lt_mul_of_pos_left hv' hD
    set u : ℝ := 16 ^ s / 4
    have h6 : 0 ≤ (14 * u + 1) * (3 - 18 * u) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ ‖Y.1‖ ^ 2 * ((1 - 14 * u) * (18 * u + 3)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    simp only [outerDen] at h3 h5
    linarith
  · obtain ⟨v, hv, hv'⟩ := h2 true
    have h3 := norm_sq_foot_true hD.ne' (hv.trans h1.symm)
    by_contra hs
    have h4 : 16 ≤ (16 : ℝ) ^ s / 4 := by
      have h5 := Real.rpow_le_rpow_of_exponent_le (x := 16) (by norm_num) (not_lt.1 hs)
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num),
        sixteen_rpow_half] at h5
      linarith
    have h5 := mul_lt_mul_of_pos_left hv' hD
    set u : ℝ := 16 ^ s / 4
    have h6 : 0 ≤ (u / 2 + 7) * (3 / 2 * u - 9) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ ‖Y.1‖ ^ 2 * ((u / 2 - 7) * (3 / 2 * u + 9)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    simp only [outerDen] at h3 h5
    linarith

/-- The points of the inverted tube with the parameter in `[0, 1]` are off the half-balls and the
segment. -/
theorem halfInvert_modelTube_notMem {s : ℝ} {Y : EuclideanHalfSpace 3} (hs : s ∈ Icc (0 : ℝ) 1)
    (hY : s = 1 / 2 → Y.1 ≠ 0) : halfInvert (modelTube s Y) ∉ dumbbell (1 / 2) := by
  have hu : (0 : ℝ) < 16 ^ s / 4 := by positivity
  have hu1 : 1 / 4 ≤ (16 : ℝ) ^ s / 4 := by
    have := Real.one_le_rpow (x := 16) (by norm_num) hs.1
    linarith
  have hu2 : (16 : ℝ) ^ s / 4 ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 16) (by norm_num) hs.2
    rw [Real.rpow_one] at this
    linarith
  have hD := outerDen_pos hu fun h => hY (rpow_div_four_eq_one_iff.1 h)
  rintro (⟨b, v, hv, h⟩ | ⟨t, ht, h⟩)
  · have hv' : ‖v.1‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg v.1]
    have h2 := mul_le_mul_of_nonneg_left hv' hD.le
    cases b
    · have h1 := norm_sq_foot_false hD.ne' h
      set u : ℝ := 16 ^ s / 4
      have h3 : 0 < (14 * u + 1) * (18 * u - 3) := mul_pos (by linarith) (by linarith)
      have h4 : 0 ≤ ‖Y.1‖ ^ 2 * ((14 * u - 1) * (18 * u + 3)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      simp only [outerDen] at h1 h2
      nlinarith
    · have h1 := norm_sq_foot_true hD.ne' h
      set u : ℝ := 16 ^ s / 4
      have h3 : 0 < (u / 2 + 7) * (9 - 3 / 2 * u) := mul_pos (by linarith) (by linarith)
      have h4 : 0 ≤ ‖Y.1‖ ^ 2 * ((7 - u / 2) * (3 / 2 * u + 9)) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
      simp only [outerDen] at h1 h2
      nlinarith
  · rw [halfInvert_modelTube_eq] at h
    set u : ℝ := 16 ^ s / 4
    have h1 : t = (1 + ‖Y.1‖ ^ 2) * (u ^ 2 - 1) / outerDen u Y := congrArg (fun x => x.1 1) h
    have h2 : 0 = (4 * u / outerDen u Y) • Y.1 := by
      have h3 := congrArg (fun x => (aside x).1) h
      rwa [aside_beside, aside_beside] at h3
    have h3 : Y.1 = 0 := (smul_eq_zero.1 h2.symm).resolve_left (by positivity)
    rw [eq_div_iff hD.ne'] at h1
    simp only [outerDen, h3, norm_zero] at h1 hD
    have h4 : u - 1 ≠ 0 := fun h4 => by simp [h4] at hD
    have h5 : t * (u - 1) = u + 1 := mul_right_cancel₀ h4 (by linarith)
    nlinarith [sq_le_one_iff_abs_le_one t |>.2 (abs_le.2 ht), sq_nonneg (u - 1)]

/-! ### The half-space round the cocore -/

/-- The inversion of the half-space is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_halfInvert {x : EuclideanHalfSpace 4} (hx : x.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ halfInvert x := by
  have h (y : EuclideanHalfSpace 4) (hy : y.1 ≠ 0) : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ halfInvert y :=
    contMDiffAt_of_ambient (F := EuclideanGeometry.inversion 0 1)
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy)
      (Eventually.of_forall fun _ => rfl)
  have h0 (y : EuclideanHalfSpace 4) (hy : y.1 ≠ 0) : (halfInvert y).1 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_halfInvert]
    exact inv_ne_zero (norm_ne_zero_iff.2 hy)
  exact ⟨{
      toFun := halfInvert
      invFun := halfInvert
      source := {y | y.1 ≠ 0}
      target := {y | y.1 ≠ 0}
      map_source' := h0
      map_target' := h0
      left_inv' := fun y _ => halfInvert_halfInvert y
      right_inv' := fun y _ => halfInvert_halfInvert y
      open_source := isOpen_ne_fun continuous_subtype_val continuous_const
      open_target := isOpen_ne_fun continuous_subtype_val continuous_const
      contMDiffOn_toFun := fun y hy => (h y hy).contMDiffWithinAt
      contMDiffOn_invFun := fun y hy => (h y hy).contMDiffWithinAt }, hx, fun _ _ => rfl⟩

/-- The radius of the cocore. -/
def cocoreRadius : ℝ :=
  Real.pi / (2 * Real.log 2)

/-- The radius of the cocore is positive. -/
theorem cocoreRadius_pos : 0 < cocoreRadius := by
  have := Real.log_pos one_lt_two
  have := Real.pi_pos
  unfold cocoreRadius
  positivity

/-- The map that winds the half-space off the segment round the cocore: the point of the inverted
tube with the coordinates `(s, Y)` goes to the point with the direction `s` and the place `Y`. -/
def unroll (x : EuclideanHalfSpace 4) : EuclideanHalfSpace 4 :=
  (fun q : ℝ × EuclideanHalfSpace 3 => ray cocoreRadius (-Circle.exp (2 * Real.pi * q.1)) q.2)
    (invFun (fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2) (halfInvert x))

/-- The winding map on the inverted half tube. -/
theorem unroll_halfInvert_modelTube (s : ℝ) (Y : EuclideanHalfSpace 3) :
    unroll (halfInvert (modelTube s Y)) =
      ray cocoreRadius (-Circle.exp (2 * Real.pi * s)) Y := by
  have h : Injective fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2 := fun p q h =>
    Prod.ext_iff.2 (modelTube_injective h)
  rw [unroll, halfInvert_halfInvert, leftInverse_invFun h (s, Y)]

/-- For `s` between `-1 / 2` and `3 / 2` the denominator of the ray in the direction `s` is
positive, except at the point `Y = 0` for `s = 1 / 2`. -/
theorem rayDen_exp_pos {s : ℝ} {Y : EuclideanHalfSpace 3} (h1 : -1 / 2 < s) (h2 : s < 3 / 2)
    (h : s = 1 / 2 → Y.1 ≠ 0) :
    0 < rayDen cocoreRadius (-Circle.exp (2 * Real.pi * s)) Y.1 := by
  refine rayDen_pos cocoreRadius_pos fun hY => lt_of_le_of_ne (Complex.re_le_norm _) fun h4 => ?_
  rw [norm_neg, Circle.norm_coe, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    ← Real.cos_sub_pi, Real.cos_eq_one_iff] at h4
  obtain ⟨k, hk⟩ := h4
  have h5 : s = 1 / 2 + k := by
    have := Real.pi_pos
    field_simp at hk
    linarith
  have h6 : k = 0 := by
    have h7 : (-1 : ℝ) < k := by linarith
    have h8 : (k : ℝ) < 1 := by linarith
    norm_cast at h7 h8
    omega
  exact h (by rw [h5, h6]; simp) hY

/-- The winding map is a local diffeomorphism off the feet and the segment between them. -/
theorem isLocalDiffeomorphAt_unroll {x : EuclideanHalfSpace 4} (hx : x ∉ dumbbell (1 / 2)) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ unroll x := by
  obtain ⟨s, Y, rfl, h1, h2, h3⟩ := exists_halfInvert_modelTube_eq hx
  have h4 : (modelTube s Y).1 ≠ 0 := fun h => by
    have h5 := norm_modelTube_sq s Y
    have h6 := outerDen_pos (u := 16 ^ s / 4) (by positivity)
      fun h => h3 (rpow_div_four_eq_one_iff.1 h)
    rw [h, norm_zero, eq_div_iff (by positivity)] at h5
    simp only [outerDen] at h6
    linarith
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let ν : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.neg Circle
      contMDiff_toFun := contMDiff_neg_sphere (E := ℂ)
      contMDiff_invFun := contMDiff_neg_sphere (E := ℂ) }
  have h5 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞
      (fun q : ℝ × EuclideanHalfSpace 3 => halfInvert (modelTube q.1 q.2)) (s, Y) :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_modelTube (s, Y))
      (isLocalDiffeomorphAt_halfInvert h4)
  have h6 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => -Circle.exp (2 * Real.pi * t)) s :=
    IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne' s)
      (ν.isLocalDiffeomorph _)
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (s, Y)) h5
    (IsLocalDiffeomorphAt.comp _ _
      (h6.prodMap (Diffeomorph.refl (𝓡∂ 3) (EuclideanHalfSpace 3) ∞ |>.isLocalDiffeomorph Y))
      (isLocalDiffeomorphAt_ray cocoreRadius_pos (rayDen_exp_pos h1 h2 h3)))
    (Eventually.of_forall fun q => unroll_halfInvert_modelTube q.1 q.2)

/-- The 2-handle is attached along the standard half tube. -/
theorem rayHandle_eq_unroll (s : ℝ) {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    ray cocoreRadius (-(r * Circle.exp (2 * Real.pi * s))) (bowl 1 v) =
      unroll (modelTube s (bowl r v)) := by
  have h1 : modelTube s (bowl r v) = halfInvert (modelTube s (bowl r⁻¹ v)) := by
    rw [halfInvert_modelTube (bowl_ne_zero (inv_ne_zero hr.ne') v)]
    refine congrArg (modelTube s) (Subtype.ext ?_)
    show (bowl r v).1 = (‖(bowl r⁻¹ v).1‖ ^ 2)⁻¹ • (bowl r⁻¹ v).1
    rw [norm_bowl, abs_of_pos (inv_pos.2 hr), bowl_eq_smul hr.le, bowl_eq_smul (inv_pos.2 hr).le,
      smul_smul]
    congr 1
    field_simp
  rw [h1, unroll_halfInvert_modelTube, ← mul_neg]
  refine ray_eq_of_smul hr ?_
  rw [bowl_eq_smul (inv_pos.2 hr).le, smul_inv_smul₀ hr.ne']

/-- Off the feet and the segment between them, two points of the inverted half tube whose parameters
differ by `1` correspond to each other in the half-shells of the feet. -/
theorem exists_glued {s : ℝ} {Y : EuclideanHalfSpace 3} (hs : s = 1 / 2 → Y.1 ≠ 0)
    (h : halfInvert (modelTube s Y) ∉ dumbbell (1 / 2))
    (h' : halfInvert (modelTube (s + 1) Y) ∉ dumbbell (1 / 2)) : ∃ v ∈ halfShell,
      halfInvert (modelTube s Y) = modelFoot false v ∧
        halfInvert (modelTube (s + 1) Y) = modelFoot true (halfInvert v) := by
  obtain ⟨v, hv⟩ := (modelFootDiffeomorph false).surjective (halfInvert (modelTube s Y))
  have h1 : 1 / 2 < ‖v.1‖ := by
    by_contra h1
    exact h (Or.inl ⟨false, v, not_lt.1 h1, hv⟩)
  have h0 : 0 < ‖v.1‖ := by linarith
  have h2 := modelFoot_true_halfInvert (outerDen_pos (u := 16 ^ s / 4) (by positivity)
    fun h => hs (rpow_div_four_eq_one_iff.1 h)).ne' (norm_pos_iff.1 h0) hv
  refine ⟨v, ⟨h1, ?_⟩, hv.symm, h2.symm⟩
  by_contra h3
  refine h' (Or.inl ⟨true, halfInvert v, ?_, h2⟩)
  rw [norm_halfInvert]
  exact (inv_anti₀ (by norm_num) (not_lt.1 h3)).trans_eq (by norm_num)

/-- The winding map takes equal values at points that correspond to each other in the half-shells of
the feet. -/
theorem unroll_glued {x : EuclideanHalfSpace 4} {v : EuclideanHalfSpace 4}
    (hx : x ∉ dumbbell (1 / 2)) (hv : v ∈ halfShell) (h : x = modelFoot false v) :
    unroll (modelFoot true (halfInvert v)) = unroll x := by
  obtain ⟨s, Y, rfl, -, -, hs⟩ := exists_halfInvert_modelTube_eq hx
  rw [modelFoot_true_halfInvert (outerDen_pos (u := 16 ^ s / 4) (by positivity)
    fun h => hs (rpow_div_four_eq_one_iff.1 h)).ne' (val_ne_zero_of_mem_halfShell hv) h.symm,
    unroll_halfInvert_modelTube, unroll_halfInvert_modelTube, mul_add, mul_one,
    Circle.periodic_exp]

/-- The coordinates, in the product of the circle and the half-space, of the winding map on the
inverted half tube. -/
theorem circleCoord_unroll {s : ℝ} {Y : EuclideanHalfSpace 3} (h1 : -1 / 2 < s) (h2 : s < 3 / 2)
    (h : s = 1 / 2 → Y.1 ≠ 0) : circleCoord cocoreRadius (unroll (halfInvert (modelTube s Y))) =
      (-Circle.exp (2 * Real.pi * s), Y) := by
  rw [unroll_halfInvert_modelTube]
  exact circleCoord_ray (u := -Circle.exp _) cocoreRadius_pos (rayDen_exp_pos h1 h2 h)

/-- The map identifies exactly the points that the 1-handle identifies. -/
theorem unroll_eq_iff {x y : EuclideanHalfSpace 4} (hx : x ∉ dumbbell (1 / 2))
    (hy : y ∉ dumbbell (1 / 2)) : unroll x = unroll y ↔
      x = y ∨ ∃ b, ∃ v ∈ halfShell, x = modelFoot b v ∧ y = modelFoot (!b) (halfInvert v) := by
  constructor
  · intro h
    obtain ⟨s, Y, rfl, h1, h2, h3⟩ := exists_halfInvert_modelTube_eq hx
    obtain ⟨s', Y', rfl, h1', h2', h3'⟩ := exists_halfInvert_modelTube_eq hy
    have h4 := congrArg (circleCoord cocoreRadius) h
    rw [circleCoord_unroll h1 h2 h3, circleCoord_unroll h1' h2' h3', Prod.mk.injEq, neg_inj,
      Circle.exp_eq_exp] at h4
    obtain ⟨⟨m, hm⟩, rfl⟩ := h4
    have h5 : s = s' + m := by
      have := Real.pi_pos
      field_simp at hm
      linarith
    have h6 : (-2 : ℝ) < m := by linarith
    have h7 : (m : ℝ) < 2 := by linarith
    norm_cast at h6 h7
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · obtain rfl : s' = s + 1 := by
        rw [h5]
        simp
      obtain ⟨v, hv, h8, h9⟩ := exists_glued h3 hx hy
      exact Or.inr ⟨false, v, hv, h8, h9⟩
    · obtain rfl : s = s' := by simpa using h5
      exact Or.inl rfl
    · obtain rfl : s = s' + 1 := by simpa using h5
      obtain ⟨v, hv, h8, h9⟩ := exists_glued h3' hy hx
      exact Or.inr ⟨true, halfInvert v, halfInvert_mem_halfShell hv, h9,
        by rw [halfInvert_halfInvert]; exact h8⟩
  · rintro (rfl | ⟨b, v, hv, h, h'⟩)
    · rfl
    · cases b
      · rw [h']
        exact (unroll_glued hx hv h).symm
      · rw [h, ← unroll_glued hy (halfInvert_mem_halfShell hv) h', halfInvert_halfInvert]

/-- The map misses exactly the cocore. -/
theorem image_unroll : (unroll '' (dumbbell (1 / 2))ᶜ)ᶜ =
    {x | ∃ v, rayHandle cocoreRadius (0, v) = x} := by
  ext z
  rw [mem_ofPred_eq, ← coil_eq_zero_iff cocoreRadius_pos, mem_compl_iff, not_iff_comm]
  constructor
  · intro hz
    have h1 := rayDen_circleCoord_pos cocoreRadius_pos hz
    obtain ⟨s, hs, hs'⟩ := DiscBoundary.exists_mem_Icc_exp_eq (-(circleCoord cocoreRadius z).1)
    have h2 : s = 1 / 2 → (circleCoord cocoreRadius z).2.1 ≠ 0 := fun hs h2 => by
      have h3 := congrArg (fun u : Circle => (u : ℂ)) hs'
      rw [hs, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp,
        Complex.exp_pi_mul_I] at h3
      rw [← neg_injective h3, h2] at h1
      simp [rayDen] at h1
    refine ⟨_, halfInvert_modelTube_notMem hs h2, ?_⟩
    rw [unroll_halfInvert_modelTube, hs']
    exact (congrArg (fun a => ray cocoreRadius a _) (neg_neg _)).trans
      (ray_circleCoord cocoreRadius_pos hz)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, Y, rfl, h1, h2, h3⟩ := exists_halfInvert_modelTube_eq hx
    rw [unroll_halfInvert_modelTube]
    exact coil_ray_ne_zero (u := -Circle.exp _) cocoreRadius_pos (rayDen_exp_pos h1 h2 h3)

/-! ### The identity far out -/

/-- After a diffeomorphism the map is the identity far out. -/
theorem exists_diffeomorph_unroll :
    ∃ Ψ : EuclideanHalfSpace 4 ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ EuclideanHalfSpace 4,
      ∃ R, ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → Ψ (unroll x) = x := by
  obtain ⟨F, hF, h0, hd, hb, hq⟩ := exists_farGerm
  have h1 : (modelTube (1 / 2) ⟨0, le_rfl⟩).1 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_modelTube_sq, sixteen_rpow_half]
    simp
  obtain ⟨V, hV, hVS⟩ := (mem_nhds_subtype _ _ _).1
    (isLocalDiffeomorph_modelTube.isOpenMap.image_mem_nhds hq)
  rw [h1] at hV
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨Ψ, hΨ, -⟩ := exists_diffeomorph_far hF h0 hd hb (f := unroll) ⟨2 / ε, fun x hx => by
    have h4 : ‖(halfInvert x).1‖ < ε := by
      rw [norm_halfInvert, inv_lt_comm₀ ((by positivity : 0 < 2 / ε).trans_le hx) hε]
      refine lt_of_lt_of_le ?_ hx
      rw [inv_eq_one_div]
      gcongr
      norm_num
    obtain ⟨q, hq, h5⟩ := hVS (h3 (mem_ball_zero_iff.2 h4))
    have h6 : x = halfInvert (modelTube q.1 q.2) := by
      rw [← halfInvert_halfInvert x, ← h5]
    rw [h6, unroll_halfInvert_modelTube, halfInvert_halfInvert]
    exact hq⟩
  exact ⟨Ψ, hΨ⟩

/-- A local diffeomorphism off the half-balls and the segment that is the identity far out preserves
the orientation. -/
theorem preservesAt_of_eq_far {f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4}
    (hf : ∀ x ∉ dumbbell (1 / 2), IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x) {R : ℝ}
    (hR : ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → f x = x)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))) {x : EuclideanHalfSpace 4}
    (hx : x ∉ dumbbell (1 / 2)) : (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 4) o) f x := by
  let γ : ℝ → EuclideanHalfSpace 4 := fun t => ⟨x.1 + |t| • EuclideanSpace.single 0 1, by
    simpa using add_nonneg x.2 (abs_nonneg t)⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have h0 : γ 0 = x := Subtype.ext (by simp [γ])
  have e0 (t : ℝ) : (γ t).1 0 = x.1 0 + |t| := by simp [γ]
  have e1 (t : ℝ) : (γ t).1 1 = x.1 1 := by simp [γ]
  have hx0 : 0 ≤ x.1 0 := x.2
  have h1 (t : ℝ) : γ t ∉ dumbbell (1 / 2) := by
    rintro (⟨b, v, hv, h⟩ | ⟨s, hs, h⟩)
    · obtain ⟨v', h'⟩ := (modelFootDiffeomorph b).surjective x
      change modelFoot b v' = x at h'
      refine hx (Or.inl ⟨b, v', ?_, h'⟩)
      have h4 := norm_modelFoot_sq b v
      have h5 := norm_modelFoot_sq b v'
      rw [h, e1] at h4
      rw [h'] at h5
      have h6 : ‖x.1‖ ^ 2 ≤ ‖(γ t).1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
          Fin.sum_univ_four, e0, e1, show (γ t).1 2 = x.1 2 by simp [γ],
          show (γ t).1 3 = x.1 3 by simp [γ]]
        nlinarith [abs_nonneg t]
      have h7 : ‖v'.1‖ ^ 2 ≤ ‖v.1‖ ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h7 |>.trans hv
    · have h4 : 0 = x.1 0 + |t| := (congrArg (fun y => y.1 0) h).trans (e0 t)
      have h5 : t = 0 := abs_eq_zero.1 (by linarith [abs_nonneg t])
      exact hx (Or.inr ⟨s, hs, by rw [h, h5, h0]⟩)
  have h2 : R < ‖(γ (|R| + 1)).1‖ := by
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (PiLp.norm_apply_le (γ (|R| + 1)).1 0))
    rw [e0, abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have h3 : (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 4) o) f (γ (|R| + 1)) := by
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds h2] with y hy
    exact (hR y (le_of_lt hy)).symm
  exact h3.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) (isPreconnected_range hγ)
    (by rintro _ ⟨t, rfl⟩; exact hf _ (h1 t)) (mem_range_self _) ⟨0, h0⟩

/-- **The standard cancelling pair.**  The map `f` presents the half-space as the half-space with
the standard 1-handle and the 2-handle `k`, which is attached along the standard half tube; far out
it is the identity. -/
theorem exists_cancelModel : ∃ (f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4)
    (k : ℂ × Kirby.UnknotZeroTrace.Disc → EuclideanHalfSpace 4),
    (∃ R : ℝ, ∀ x : EuclideanHalfSpace 4, R ≤ ‖x.1‖ → f x = x) ∧
    (∀ x ∉ dumbbell (1 / 2), IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
      ∀ o, (Manifold.Orientation.ofModel (𝓡∂ 4) o).PreservesAt
        (Manifold.Orientation.ofModel (𝓡∂ 4) o) f x) ∧
    (∀ x ∉ dumbbell (1 / 2), ∀ y ∉ dumbbell (1 / 2), f x = f y ↔
      x = y ∨ ∃ b, ∃ v ∈ halfShell, x = modelFoot b v ∧ y = modelFoot (!b) (halfInvert v)) ∧
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 4) ∞ k ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → ∀ v : Kirby.UnknotZeroTrace.Disc,
      k (r * Circle.exp (2 * Real.pi * s), v) = f (modelTube s (bowl r v.val))) ∧
    (∀ v w, k (0, v) = k (0, w) → v = w) ∧
    (f '' (dumbbell (1 / 2))ᶜ)ᶜ = {x | ∃ v, k (0, v) = x} := by
  obtain ⟨Ψ, R, hR⟩ := exists_diffeomorph_unroll
  have hf (x) (hx : x ∉ dumbbell (1 / 2)) :
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x => Ψ (unroll x)) x :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_unroll hx) (Ψ.isLocalDiffeomorph _)
  refine ⟨fun x => Ψ (unroll x), fun p => Ψ (rayHandle cocoreRadius p), ⟨R, hR⟩,
    fun x hx => ⟨hf x hx, fun o => preservesAt_of_eq_far hf hR o hx⟩,
    fun x hx y hy => Ψ.injective.eq_iff.trans (unroll_eq_iff hx hy), fun p =>
      IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_rayHandle cocoreRadius_pos p)
        (Ψ.isLocalDiffeomorph _),
    fun s _ r hr v => congrArg Ψ (rayHandle_eq_unroll s hr v.val), fun v w h => ?_, ?_⟩
  · have h1 := congrArg (handleCoord cocoreRadius) (Ψ.injective h)
    rw [handleCoord_rayHandle cocoreRadius_pos, handleCoord_rayHandle cocoreRadius_pos] at h1
    exact congrArg Prod.snd h1
  · rw [← image_image Ψ unroll]
    refine (image_compl_eq (f := Ψ) Ψ.bijective).symm.trans ?_
    rw [image_unroll]
    ext x
    simp

end FurtherNotions.RelativeHandlebody

end
