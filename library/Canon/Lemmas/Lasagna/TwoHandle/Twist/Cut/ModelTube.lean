/-
The tube of the model of the cut as a diagram in the unit ball.
-/
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Circles
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Field
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ball
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# The tube of the model

The part of the tube in the unit ball meets the sphere in two circles.  For `s₁, s₂` in `[0, 1]`,
the second `0` unless the first is `1`, the field `waistField θ v s₁ s₂` is nowhere tangent to it;
at `(0, 0)` it is the field of the model and at `(1, 1)` it is vertical around the waist.  So
for each of them the tube is a diagram without balls with one output link.

## Main definitions and results

* `Lasagna.TwistModel.waistField`: the fields.
* `Lasagna.TwistModel.outerLink v`: the output link.
* `Lasagna.TwistModel.exists_tubeDiagram`: the diagrams.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The sheet is in the unit ball where this is not negative. -/
def modelBound (q : Slice) : ℝ := 1 - (‖q.1‖ ^ 2 + q.2 ^ 2)

theorem contDiff_modelBound : ContDiff ℝ ∞ modelBound :=
  contDiff_const.sub (((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2))

theorem norm_modelCoord_lift_le_iff {q : Slice} :
    ‖modelCoord (lift q)‖ ≤ 1 ↔ 0 ≤ modelBound q := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_modelCoord, lift_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, modelBound, sub_nonneg]

theorem modelWindow_eq (R : ℝ → ℝ) (τ : ℝ) :
    modelWindow R τ = {q | modelFn R τ q = 0 ∧ 0 ≤ modelBound q} := by
  ext q
  exact and_congr_right fun _ => norm_modelCoord_lift_le_iff

/-- Away from the middle a sheet of the model is given by the profile alone. -/
theorem modelFn_of_quarter_le {q : Slice} (R : ℝ → ℝ) (τ : ℝ) (h : 1 / 4 ≤ ‖q.1‖ ^ 2) :
    modelFn R τ q = 1 - R (4 * q.2) := by
  rw [modelFn, capFun, rise_eq_zero (by norm_num) (by linarith)]
  ring

theorem modelFn_eventuallyEq_flat {q : Slice} (R : ℝ → ℝ) (τ : ℝ) (h : 1 / 4 < ‖q.1‖ ^ 2) :
    modelFn R τ =ᶠ[𝓝 q] fun y => 1 - R (4 * y.2) := by
  filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)]
    with y hy
  exact modelFn_of_quarter_le R τ (le_of_lt hy)

/-- A profile takes the value `1` at the heights of the discs only. -/
theorem IsNeckProfile.height_cases {R : ℝ → ℝ} (hR : IsNeckProfile R) {x : ℝ}
    (h : R (4 * x) = 1) : x = 3 / 8 ∨ x = -(3 / 8) := by
  have habs : |4 * x| = 3 / 2 := by
    rcases lt_trichotomy |4 * x| (3 / 2) with e | e | e
    · exact absurd h (hR.lt_one_of_lt e).ne
    · exact e
    · exact absurd h (hR.one_lt e).ne'
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).1 habs with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The sheet stays between the heights of the discs. -/
theorem sq_height_le {q : Slice} (h : modelFn tubeProfile 1 q = 0) : q.2 ^ 2 ≤ 9 / 64 := by
  by_contra hc
  have habs : 3 / 2 < |4 * q.2| := by nlinarith [sq_abs (4 * q.2), abs_nonneg (4 * q.2), not_le.1 hc]
  have h1 := isNeckProfile_tubeProfile.one_lt habs
  have h2 := (capFun_mem_Icc (v := 1 - 4 * ‖q.1‖ ^ 2) (sub_le_self _ (by positivity))).1
  rw [modelFn] at h
  linarith

/-- The zeros of the tube are regular. -/
theorem fderiv_modelFn_tube_ne_zero {q : Slice} (h : modelFn tubeProfile 1 q = 0) :
    fderiv ℝ (modelFn tubeProfile 1) q ≠ 0 := fun hz => by
  set t := 1 - 4 * ‖q.1‖ ^ 2 with ht
  have hd := contDiff_modelFn_tube.differentiable (by simp) q
  rcases le_or_gt t 0 with htp | htp
  · have h1 : tubeProfile (4 * q.2) = 1 := by
      rw [modelFn, ← ht, capFun, rise_eq_zero (by norm_num) htp] at h
      linarith
    have habs : |4 * q.2| = 3 / 2 := by
      rcases isNeckProfile_tubeProfile.height_cases h1 with e | e <;> rw [e] <;> norm_num
    have hs : HasDerivAt (fun x : ℝ => 1 - tubeProfile (4 * x))
        (-((2 * |4 * q.2| - 1) * |4 * q.2| / (4 * q.2) * (4 * 1))) q.2 :=
      ((isNeckProfile_tubeProfile.hasDerivAt (X := 4 * q.2) (by rw [habs]; norm_num)).comp q.2
        ((hasDerivAt_id q.2).const_mul 4)).const_sub 1
    have hc : capFun t = 0 := by rw [capFun, rise_eq_zero (by norm_num) htp, mul_zero]
    have hline := (hd.hasFDerivAt.comp_hasDerivAt_of_eq q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) (Prod.mk.eta).symm)
    have e : (modelFn tubeProfile 1 ∘ fun x : ℝ => (q.1, id x)) =
        fun x => 1 - tubeProfile (4 * x) := funext fun x => by
      simp [modelFn, ← ht, hc]
    rw [e, hz] at hline
    have := hs.unique hline
    rcases isNeckProfile_tubeProfile.height_cases h1 with e | e <;>
      rw [habs, e] at this <;> norm_num at this
  · have hr : 0 < rise 0 (3 / 5) t :=
      Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))
    have hdc : HasDerivAt capFun (1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t) t :=
      (hasDerivAt_id t).mul ((contDiff_rise.differentiable (by simp) t).hasDerivAt)
    have hpos : 0 < 1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t := by
      have := mul_nonneg htp.le (deriv_rise_nonneg (a := 0) (u := t) (by norm_num : (0:ℝ) < 3 / 5))
      linarith
    have hw : q.1 ≠ 0 := fun e => by
      have := tubeProfile_pos (4 * q.2)
      rw [modelFn, e, capFun, rise_eq_one (by norm_num) (by norm_num)] at h
      simp at h
      linarith
    -- along the ray the bump goes down
    have hu : HasDerivAt (fun s : ℝ => 1 - 4 * ((1 + s) ^ 2 * ‖q.1‖ ^ 2)) (-(8 * ‖q.1‖ ^ 2)) 0 := by
      have h2 := (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖q.1‖ ^ 2)).const_mul
        4).const_sub 1
      simp only [id_eq, add_zero, one_pow, Nat.cast_ofNat, mul_one] at h2
      exact h2.congr_deriv (by ring)
    have hs : HasDerivAt (fun s : ℝ => 1 - tubeProfile (4 * q.2) -
        capFun (1 - 4 * ((1 + s) ^ 2 * ‖q.1‖ ^ 2)))
        (-((1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t) * -(8 * ‖q.1‖ ^ 2))) 0 :=
      (hdc.comp_of_eq 0 hu (by simp [ht])).const_sub _
    have hline := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q.1).prodMk (hasDerivAt_const 0 q.2))
      (by simp)
    have e : (modelFn tubeProfile 1 ∘ fun s : ℝ => ((1 + id s) • q.1, q.2)) = fun s =>
        1 - tubeProfile (4 * q.2) - capFun (1 - 4 * ((1 + s) ^ 2 * ‖q.1‖ ^ 2)) := funext fun s => by
      simp only [Function.comp_apply, id_eq, modelFn, one_mul, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [e, hz] at hline
    have := hs.unique hline
    simp only [zero_apply, neg_eq_zero, mul_eq_zero, neg_eq_zero] at this
    rcases this with e | e
    · linarith
    · exact hw (by simpa using e)

theorem isCompact_modelWindow : IsCompact (modelWindow tubeProfile 1) := by
  rw [modelWindow_eq]
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq contDiff_modelFn_tube.continuous continuous_const).inter
      (isClosed_le continuous_const contDiff_modelBound.continuous))
    (((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isBounded
      |>.subset fun q ⟨_, hq⟩ => ?_)
  have hq' : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 := sub_nonneg.1 hq
  refine ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)⟩
  · nlinarith [norm_nonneg q.1, sq_nonneg q.2]
  · nlinarith [sq_nonneg ‖q.1‖]

/-- On the edge the sheet is flat and outside `‖w‖² = 3/4`. -/
theorem edge_flat {q : Slice} (h : modelFn tubeProfile 1 q = 0) (hb : modelBound q = 0) :
    55 / 64 ≤ ‖q.1‖ ^ 2 ∧ (q.2 = 3 / 8 ∨ q.2 = -(3 / 8)) := by
  have hx := sq_height_le h
  have hu : 55 / 64 ≤ ‖q.1‖ ^ 2 := by rw [modelBound] at hb; linarith
  refine ⟨hu, isNeckProfile_tubeProfile.height_cases ?_⟩
  rw [modelFn_of_quarter_le _ _ (by linarith)] at h
  linarith

/-- On a flat part the derivative of the sheet sees the height only. -/
theorem fderiv_modelFn_flat {q : Slice} {R : ℝ → ℝ} (hR : IsNeckProfile R) (τ : ℝ)
    (hu : 1 / 4 < ‖q.1‖ ^ 2) (h : modelFn R τ q = 0) (v : Slice) :
    fderiv ℝ (modelFn R τ) q v = (if 0 < q.2 then -8 else 8) * v.2 := by
  have he := modelFn_eventuallyEq_flat R τ hu
  have h1 : R (4 * q.2) = 1 := by rw [he.self_of_nhds] at h; linarith
  have habs : |4 * q.2| = 3 / 2 := by
    rcases hR.height_cases h1 with e | e <;> rw [e] <;> norm_num
  have hd : HasFDerivAt (fun y : Slice => 1 - R (4 * y.2))
      (-(((2 * |4 * q.2| - 1) * |4 * q.2| / (4 * q.2)) •
        ((4 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ))) q :=
    (((hR.hasDerivAt (X := 4 * q.2) (by rw [habs]; norm_num)).comp_hasFDerivAt q
      (hasFDerivAt_snd.const_mul (4 : ℝ)))).const_sub 1
  rw [he.fderiv_eq, hd.fderiv]
  simp only [neg_apply, smul_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, habs]
  rcases hR.height_cases h1 with e | e <;> rw [e] <;> norm_num <;> ring

/-! ### The fields -/

/-- The fields between that of the model and one that is vertical around the waist. -/
def waistField (θ : Bool → ℝ) (v : Bool → ℂ) (s₁ s₂ : ℝ) (q : Slice) : ℂ × ℂ :=
  (1 - rise (1 / 4) (1 / 20) (‖q.1‖ ^ 2)) •
      ((1 - s₂ * fall (1 / 8) (1 / 16) (‖q.1‖ ^ 2)) • turnVector (modelFn tubeProfile 1)
          (fun y => (1 - s₁ * fall (3 / 16) (1 / 16) (‖y.1‖ ^ 2)) * modelAngle θ y) q +
        (s₂ * fall (1 / 8) (1 / 16) (‖q.1‖ ^ 2) * (FoldModel.fieldLength / 4)) • normalVec) +
    rise (1 / 4) (1 / 20) (‖q.1‖ ^ 2) • ((0 : ℂ), sideVec v q.2) + rimShift v q

theorem waistField_zero (θ : Bool → ℝ) (v : Bool → ℂ) (q : Slice) :
    waistField θ v 0 0 q = modelField θ v q + rimShift v q := by
  simp [waistField, modelField]

/-- Outside the neighbourhood of the waist all the fields agree. -/
theorem waistField_of_ge {θ : Bool → ℝ} {v : Bool → ℂ} (s₁ s₂ : ℝ) {q : Slice}
    (h : 3 / 16 ≤ ‖q.1‖ ^ 2) : waistField θ v s₁ s₂ q = modelField θ v q + rimShift v q := by
  simp only [waistField, modelField, fall_eq_zero (by norm_num : (0 : ℝ) < 1 / 16) h,
    fall_eq_zero (by norm_num : (0 : ℝ) < 1 / 16) (show (1 : ℝ) / 8 ≤ ‖q.1‖ ^ 2 by linarith),
    mul_zero, sub_zero, one_smul, zero_mul, zero_smul, add_zero, turnVector, one_mul]

/-- Around the waist the last field is vertical. -/
theorem waistField_one {θ : Bool → ℝ} {v : Bool → ℂ} {q : Slice} (h : ‖q.1‖ ^ 2 ≤ 1 / 16) :
    waistField θ v 1 1 q = (FoldModel.fieldLength / 4) • normalVec := by
  have hf : fall (1 / 8) (1 / 16) (‖q.1‖ ^ 2) = 1 := fall_eq_one (by norm_num) (by linarith)
  rw [waistField, rimShift, hf, rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 20)
    (show ‖q.1‖ ^ 2 ≤ 1 / 4 by linarith), rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 2)
    (show ‖q.1‖ ^ 2 ≤ 3 / 10 by linarith)]
  simp

theorem contDiff_waistField (θ : Bool → ℝ) (v : Bool → ℂ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice => waistField θ v p.1 p.2.1 p.2.2 := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice => p.2.2 := contDiff_snd.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice => ‖p.2.2.1‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp hq)
  have hM := contDiff_modelFn_tube
  have hA : ContDiff ℝ ∞ (modelAngle θ) := by unfold modelAngle; fun_prop
  have hS : ContDiff ℝ ∞ (sideVec v) := by unfold sideVec; fun_prop
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice =>
      (1 - p.1 * fall (3 / 16) (1 / 16) (‖p.2.2.1‖ ^ 2)) * modelAngle θ p.2.2 :=
    (contDiff_const.sub (contDiff_fst.mul (contDiff_fall.comp hu))).mul (hA.comp hq)
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice =>
      p.2.1 * fall (1 / 8) (1 / 16) (‖p.2.2.1‖ ^ 2) :=
    (contDiff_fst.comp contDiff_snd).mul (contDiff_fall.comp hu)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice => rise (1 / 4) (1 / 20) (‖p.2.2.1‖ ^ 2) :=
    contDiff_rise.comp hu
  have hr2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice =>
      -(64 / 55 * rise (3 / 10) (1 / 2) (‖p.2.2.1‖ ^ 2) * p.2.2.2 * (sideVec v p.2.2.2).re) :=
    (((contDiff_const.mul (contDiff_rise.comp hu)).mul (contDiff_snd.comp hq)).mul
      (Complex.reCLM.contDiff.comp (hS.comp (contDiff_snd.comp hq)))).neg
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × Slice => turnVector (modelFn tubeProfile 1)
      (fun y => (1 - p.1 * fall (3 / 16) (1 / 16) (‖y.1‖ ^ 2)) * modelAngle θ y) p.2.2 :=
    (lift.contDiff.comp ((Real.contDiff_sin.comp hθ).smul
      ((contDiff_gradient hM).comp hq))).add (((Real.contDiff_cos.comp hθ).mul
        ((contDiff_fderiv_gradient hM).comp hq)).smul contDiff_const)
  exact (((contDiff_const.sub hr).smul (((contDiff_const.sub hf).smul ht).add
    ((hf.mul contDiff_const).smul contDiff_const))).add (hr.smul (contDiff_const.prodMk
      (hS.comp (contDiff_snd.comp hq))))).add
        ((hr2.smul (contDiff_fst.comp hq)).prodMk contDiff_const)

/-- The admissible parameters of the fields. -/
def waistRange : Set (ℝ × ℝ) :=
  {s | s.1 ∈ Icc (0 : ℝ) 1 ∧ s.2 ∈ Icc (0 : ℝ) 1 ∧ (s.2 = 0 ∨ s.1 = 1)}

/-- The shift is tangent to the sheet. -/
theorem code_rimShift {v : Bool → ℂ} {q : Slice} (h : modelFn tubeProfile 1 q = 0) :
    code (modelFn tubeProfile 1) q (rimShift v q) = 0 := by
  rcases le_or_gt (‖q.1‖ ^ 2) (3 / 10) with hu | hu
  · rw [rimShift, rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hu]
    simp
    exact map_zero _
  · rw [code_apply, fderiv_modelFn_flat isNeckProfile_tubeProfile 1 (by linarith) h]
    simp [rimShift, proj, height]
    rfl

/-- The fields have a code along an angle. -/
theorem code_waistField {θ : Bool → ℝ} {v : Bool → ℂ} (hv : HasSideAngles θ v) {s : ℝ × ℝ}
    (hs : s ∈ waistRange) {q : Slice} (h : modelFn tubeProfile 1 q = 0) :
    code (modelFn tubeProfile 1) q (waistField θ v s.1 s.2 q) ≠ 0 := by
  have hreg := fderiv_modelFn_tube_ne_zero h
  rcases le_or_gt (3 / 16) (‖q.1‖ ^ 2) with hu | hu
  · obtain ⟨c, hc, e⟩ := code_modelField hv h hreg
    rw [waistField_of_ge _ _ hu, map_add, code_rimShift h, add_zero, e]
    exact smul_ne_zero hc.ne' (angleDir_ne_zero _)
  have hr : rise (1 / 4) (1 / 20) (‖q.1‖ ^ 2) = 0 := rise_eq_zero (by norm_num) (by linarith)
  rw [waistField, map_add, code_rimShift h, add_zero, hr, sub_zero, one_smul, zero_smul, add_zero,
    map_add, map_smul, map_smul, code_turnVector]
  set g := fderiv ℝ (modelFn tubeProfile 1) q (gradient (modelFn tubeProfile 1) q)
  have hg : 0 < g := fderiv_gradient_pos hreg
  set σ := s.2 * fall (1 / 8) (1 / 16) (‖q.1‖ ^ 2) with hσ
  set φ := (1 - s.1 * fall (3 / 16) (1 / 16) (‖q.1‖ ^ 2)) * modelAngle θ q with hφ
  obtain ⟨-, ⟨h0, h1⟩, hcase⟩ := hs
  obtain ⟨f0, f1⟩ := fall_mem_Icc (b := 1 / 8) (w := 1 / 16) (u := ‖q.1‖ ^ 2)
  have hn : code (modelFn tubeProfile 1) q normalVec = angleDir 0 := by
    rw [code_apply, angleDir]
    apply Complex.ext <;> simp [normalVec, proj, height]
    exact map_zero _
  rw [hn]
  by_cases hσ0 : σ = 0
  · rw [hσ0, sub_zero, zero_mul, zero_smul, add_zero, one_smul]
    exact smul_ne_zero hg.ne' (angleDir_ne_zero _)
  -- with a vertical part the angle is zero
  have hs2 : s.2 ≠ 0 := fun e => hσ0 (by rw [hσ, e, zero_mul])
  have hu8 : ‖q.1‖ ^ 2 < 1 / 8 := by
    by_contra hc
    exact hσ0 (by rw [hσ, fall_eq_zero (by norm_num) (not_lt.1 hc), mul_zero])
  have hφ0 : φ = 0 := by
    rw [hφ, hcase.resolve_left hs2, fall_eq_one (by norm_num) (by linarith)]
    ring
  rw [hφ0, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) (angleDir_ne_zero _)
  have hσp : 0 < σ := lt_of_le_of_ne (mul_nonneg h0 f0) (Ne.symm hσ0)
  have hσ1 : σ ≤ 1 := mul_le_one₀ h1 f0 f1
  have := FoldModel.fieldLength_pos
  nlinarith [mul_pos hσp this, mul_nonneg (sub_nonneg.2 hσ1) hg.le]

/-! ### The output link -/

/-- The two circles in which the sheets meet the unit sphere. -/
def outerCircles : AxisCircles 2 where
  height := ![3 / 8, -(3 / 8)]
  radius _ := Real.sqrt 55 / 8
  sense := ![-1, 1]
  field _ := 1
  radius_pos' _ := by positivity
  sense_eq' i := by fin_cases i <;> simp
  field_ne' _ := one_ne_zero
  sq_add_sq' i := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 55 by norm_num)
    fin_cases i <;> simp <;> linear_combination (1 / 64 : ℝ) * this
  height_injective' i j h := by fin_cases i <;> fin_cases j <;> norm_num at h <;> rfl

/-- The side of a circle. -/
def outerSide (i : Fin 2) : Bool := i = 0

/-- The point of the plane on a circle. -/
def outerPlane (i : Fin 2) (t : ℝ) : ℂ :=
  (Real.sqrt 55 / 8) • (⟨Real.cos (outerCircles.sense i * t),
    Real.sin (outerCircles.sense i * t)⟩ : ℂ)

theorem point_outerCircles (i : Fin 2) (t : ℝ) :
    outerCircles.point i t = modelCoord (outerPlane i t, (outerCircles.height i : ℂ)) := by
  obtain ⟨a, b, c, d⟩ := modelCoord_apply (outerPlane i t, (outerCircles.height i : ℂ))
  ext j
  fin_cases j <;> simp only [AxisCircles.point, Fin.zero_eta, Fin.isValue, a, b, c, d, Fin.reduceFinMk] <;>
    simp [outerPlane, outerCircles]

theorem norm_sq_outerPlane (i : Fin 2) (t : ℝ) : ‖outerPlane i t‖ ^ 2 = 55 / 64 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 55 by norm_num)
  rw [outerPlane, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, div_pow, this]
  norm_num

/-- The field of the link: the value of the side made tangent to the sphere. -/
def outerVec (v : Bool → ℂ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  modelCoord ((-(64 / 55 * outerCircles.height i * (v (outerSide i)).re)) • outerPlane i t,
    v (outerSide i))

theorem inner_outerVec (v : Bool → ℂ) (i : Fin 2) (t : ℝ) :
    inner ℝ (outerCircles.point i t) (outerVec v i t) = 0 := by
  have h := norm_sq_outerPlane i t
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  rw [point_outerCircles, outerVec, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [(modelCoord_apply _).1, (modelCoord_apply _).2.1, (modelCoord_apply _).2.2.1,
    (modelCoord_apply _).2.2.2, Complex.smul_re, Complex.smul_im, Complex.ofReal_re,
    Complex.ofReal_im, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  linear_combination (-(64 / 55 : ℝ) * outerCircles.height i * (v (outerSide i)).re) * h

/-- The circles moved along their field. -/
def outerSweep (v : Bool → ℂ) (i : Fin 2) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + p.2 ^ 2 * ‖outerVec v i p.1‖ ^ 2))⁻¹ •
    (outerCircles.point i p.1 + p.2 • outerVec v i p.1)

theorem norm_outerSweep (v : Bool → ℂ) (i : Fin 2) (p : ℝ × ℝ) : ‖outerSweep v i p‖ = 1 := by
  have h : ‖outerCircles.point i p.1 + p.2 • outerVec v i p.1‖ ^ 2 =
      1 + p.2 ^ 2 * ‖outerVec v i p.1‖ ^ 2 := by
    rw [norm_add_sq_real, outerCircles.norm_sq_point, real_inner_smul_right, inner_outerVec,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hp : 0 < Real.sqrt (1 + p.2 ^ 2 * ‖outerVec v i p.1‖ ^ 2) := by positivity
  rw [outerSweep, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← h,
    Real.sqrt_sq (norm_nonneg _), inv_mul_cancel₀]
  intro e
  rw [e] at h
  nlinarith [mul_nonneg (sq_nonneg p.2) (sq_nonneg ‖outerVec v i p.1‖)]

theorem contDiff_outerVec (v : Bool → ℂ) (i : Fin 2) : ContDiff ℝ ∞ (outerVec v i) := by
  have h : ContDiff ℝ ∞ (outerPlane i) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).const_smul (Real.sqrt 55 / 8)
  exact modelCoord.contDiff.comp ((h.const_smul _).prodMk contDiff_const)

theorem contDiff_outerSweep (v : Bool → ℂ) (i : Fin 2) : ContDiff ℝ ∞ (outerSweep v i) := by
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => outerVec v i p.1 :=
    (contDiff_outerVec v i).comp contDiff_fst
  exact (((contDiff_const.add ((contDiff_snd.pow 2).mul (hF.norm_sq ℝ))).sqrt
    fun p => by positivity).inv fun p => by positivity).smul
      (((outerCircles.contDiff_point i).comp contDiff_fst).add (contDiff_snd.smul hF))

/-- The framing vectors of the output link. -/
def outerFraming (v : Bool → ℂ) (i : Fin 2) (t : ℝ) :
    TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
    (fun p => (⟨outerSweep v i p, mem_sphere_zero_iff_norm.2 (norm_outerSweep v i p)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩

theorem contMDiff_outerFraming (v : Bool → ℂ) (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (outerFraming v i) := by
  refine ((ContMDiff.codRestrict_sphere (contDiff_outerSweep v i).contMDiff _).contMDiff_tangentMap
    (m := ∞) (by simp)).comp fun t => ?_
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).contMDiffAt, ?_⟩
  exact contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ))) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp)

theorem proj_outerFraming (v : Bool → ℂ) (i : Fin 2) (t : ℝ) :
    (outerFraming v i t).proj = outerCircles.curve i t := by
  refine Subtype.ext ?_
  rw [AxisCircles.curve, AxisCircles.coe_sweep_zero]
  show outerSweep v i (t, 0) = _
  simp [outerSweep]

theorem tangentMap_coe_outerFraming (v : Bool → ℂ) (i : Fin 2) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (outerFraming v i t) = ⟨outerCircles.point i t, outerVec v i t⟩ := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => (⟨outerSweep v i p,
      mem_sphere_zero_iff_norm.2 (norm_outerSweep v i p)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ContMDiff.codRestrict_sphere (contDiff_outerSweep v i).contMDiff _
  rw [outerFraming, ← tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ))
    (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
    (hs.mdifferentiable (by simp) _)]
  refine Bundle.TotalSpace.ext (show outerSweep v i (t, 0) = _ by simp [outerSweep]) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (outerSweep v i) (t, 0) ((0 : ℝ), (1 : ℝ)) = _
  rw [mfderiv_eq_fderiv]
  have hline : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
  refine ((((contDiff_outerSweep v i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    hline).unique ?_)
  have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * ‖outerVec v i t‖ ^ 2))⁻¹) 0 0 := by
    have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * ‖outerVec v i t‖ ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖outerVec v i t‖ ^ 2)).const_add
        (1 : ℝ)
    refine ((h.sqrt (by norm_num)).fun_inv (by norm_num)).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun s : ℝ => outerCircles.point i t + s • outerVec v i t)
      (outerVec v i t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (outerVec v i t)).const_add
      (outerCircles.point i t)
  exact ((h1.fun_smul h2).congr_deriv (by simp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [outerSweep])

/-- **The output link of the model**, for values which are not zero. -/
def outerLink (v : Bool → ℂ) (hv : ∀ b, v b ≠ 0) : SphereLink where
  tangents := outerCircles.link.tangents
  framing := {w | ∃ i t, w = outerFraming v i t}
  exists_parametrization' := by
    have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) := by
      rintro ⟨p, a⟩ ⟨q, b⟩ e
      obtain rfl : p = q := Subtype.ext (congrArg Bundle.TotalSpace.proj e)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere p
        (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e).2)))
    refine ⟨2, outerCircles.curves, outerFraming v, contMDiff_outerFraming v,
      fun i t => hinj ?_, fun i t => proj_outerFraming v i t, fun i t c e => ?_, rfl, rfl⟩
    · rw [tangentMap_coe_outerFraming, tangentMap_coe_outerFraming,
        outerCircles.point_periodic i t]
      congr 1
      rcases outerCircles.sense_eq' i with h | h
      · simp only [outerVec, outerPlane, h, one_mul, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rfl
      · simp only [outerVec, outerPlane, h, neg_one_mul, Real.cos_neg, Real.sin_neg,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
        rfl
    · have h' := congrArg (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) e
      rw [tangentMap_coe_outerFraming] at h'
      have h : outerVec v i t = c • outerCircles.velocity i t := by
        refine (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp h').2).trans ?_
        show mfderiv (𝓡 3) (𝓡 4) _ (outerCircles.curve i t) (c • _) = _
        exact (map_smul _ c _).trans (congrArg (c • ·) (outerCircles.mfderiv_coe_curve i t))
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) h
      simp [outerVec, (modelCoord_apply _).1, (modelCoord_apply _).2.2.2,
        AxisCircles.velocity] at h0 h3
      exact hv (outerSide i) (Complex.ext h0 h3)

/-! ### The diagrams -/

/-- The vertical line through a flat point: the positive bases of the sheet there. -/
theorem flat_mem_levelFrames {R : ℝ → ℝ} (hR : IsNeckProfile R) {τ : ℝ} {q : Slice} {a c : ℂ}
    (hq : q ∈ modelWindow R τ) (hu : 1 / 4 < ‖q.1‖ ^ 2)
    (h : 0 < (if 0 < q.2 then -1 else 1) * (a.re * c.im - a.im * c.re)) :
    (liftVec q (a, 0), liftVec q (c, 0)) ∈ levelFrames (modelFn R τ) (modelWindow R τ) := by
  have hd := fderiv_modelFn_flat hR τ hu hq.1
  refine ⟨q, (a, 0), (c, 0), hq, hq.1, by simp [hd], by simp [hd], ?_, rfl⟩
  refine (sliceDet_pos_iff (n := ((0 : ℂ), if 0 < q.2 then (-1 : ℝ) else 1)) ?_ (by simp [hd])
    (by simp [hd])).2 ?_
  · rw [hd]; split_ifs <;> norm_num
  · rw [sliceDet_apply]
    simp only [Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, zero_add]
    exact h

theorem tangentMap_modelCoord (q : ℂ × ℂ) (v : ℂ × ℂ) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord ⟨q, v⟩ = ⟨modelCoord q, modelCoord v⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord q v = _
  rw [mfderiv_eq_fderiv, modelCoord.fderiv]
  rfl

/-- A surface with the sets of the tube crosses the unit sphere along the output link. -/
theorem crosses_standard_outerLink {θ : Bool → ℝ} {v : Bool → ℂ} (hv : ∀ b, v b ≠ 0)
    (s₁ s₂ : ℝ) (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hcar : S.carrier = modelSheet tubeProfile 1) (hfr : S.frames = modelFrames tubeProfile 1)
    (hnor : S.normal = (fun q => (⟨modelCoord (lift q),
      modelCoord (waistField θ v s₁ s₂ q)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1)
    (hedge : ∀ q : Slice, q ∈ modelWindow tubeProfile 1 →
      (‖modelCoord (lift q)‖ = 1 ↔ modelBound q = 0)) :
    S.Crosses Ball.standard (outerLink v hv) := by
  -- the circles
  have hpt : ∀ i t, outerCircles.point i t =
      modelCoord (lift (outerPlane i t, outerCircles.height i)) := fun i t =>
    point_outerCircles i t
  have hmem : ∀ i t, (outerPlane i t, outerCircles.height i) ∈ modelWindow tubeProfile 1 := by
    intro i t
    refine ⟨?_, ?_⟩
    · rw [modelFn_of_quarter_le _ _ (by rw [norm_sq_outerPlane]; norm_num),
        isNeckProfile_tubeProfile.eq_one (by fin_cases i <;> norm_num [outerCircles])]
      ring
    · rw [← hpt]
      nlinarith [outerCircles.norm_sq_point i t, norm_nonneg (outerCircles.point i t)]
  have hmeet : S.carrier ∩ sphere 0 1 = {x | ∃ i t, x = outerCircles.point i t} := by
    rw [hcar]
    ext y
    constructor
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
      obtain ⟨-, hx⟩ := edge_flat hq.1 ((hedge q hq).1 (mem_sphere_zero_iff_norm.1 hy))
      obtain ⟨hq1, hq2, hq3, hq4⟩ := modelCoord_apply (lift q)
      have hn := norm_sq_modelCoord (lift q)
      rw [mem_sphere_zero_iff_norm.1 hy, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply] at hn
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, q.2 = outerCircles.height i := by
        rcases hx with e | e
        · exact ⟨0, by rw [e]; rfl⟩
        · exact ⟨1, by rw [e]; rfl⟩
      refine ⟨i, outerCircles.exists_point_eq i (x := modelCoord (lift q)) ?_ ?_ ?_⟩
      · rw [hq1, lift_apply]; exact hi
      · rw [hq4, lift_apply]; rfl
      · have hq64 : q.2 ^ 2 = 9 / 64 := by rcases hx with e | e <;> rw [e] <;> norm_num
        have h55 := Real.sq_sqrt (show (0 : ℝ) ≤ 55 by norm_num)
        rw [hq2, hq3, lift_apply]
        show q.1.re ^ 2 + q.1.im ^ 2 = (Real.sqrt 55 / 8) ^ 2
        rw [div_pow, h55]
        nlinarith
    · rintro ⟨i, t, rfl⟩
      refine ⟨hpt i t ▸ mem_image_of_mem _ (mem_image_of_mem _ (hmem i t)),
        mem_sphere_zero_iff_norm.2 ?_⟩
      nlinarith [outerCircles.norm_sq_point i t, norm_nonneg (outerCircles.point i t)]
  have hcoe : ∀ w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap w = tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) w :=
    fun w => rfl
  have hrange : range Ball.standard.sphereMap = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Subtype.range_coe
  have hK' : Ball.standard.sphereMap '' (outerLink v hv).carrier =
      {x | ∃ i t, x = outerCircles.point i t} := outerCircles.carrier_link
  refine ⟨by rw [hrange, hmeet, hK'], ?_, ?_⟩
  · rintro _ ⟨i, t, c, hc, rfl⟩
    refine ⟨modelCoord (outerPlane i t, 0), ?_, ?_⟩
    · show 0 < inner ℝ _ (outerCircles.curve i t : EuclideanSpace ℝ (Fin 4))
      rw [show (outerCircles.curve i t : EuclideanSpace ℝ (Fin 4)) = _ from
        outerCircles.coe_sweep_zero i t, point_outerCircles, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [(modelCoord_apply _).1, (modelCoord_apply _).2.1, (modelCoord_apply _).2.2.1,
        (modelCoord_apply _).2.2.2, Complex.zero_re, Complex.zero_im, RCLike.inner_apply,
        conj_trivial, mul_zero, add_zero, zero_add]
      have h := norm_sq_outerPlane i t
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      linarith
    · rw [hfr]
      refine ⟨_, flat_mem_levelFrames isNeckProfile_tubeProfile (hmem i t)
        (a := outerPlane i t) (c := c • ((Real.sqrt 55 / 8 * outerCircles.sense i) •
          (⟨-Real.sin (outerCircles.sense i * t), Real.cos (outerCircles.sense i * t)⟩ : ℂ)))
        (by show (1 : ℝ) / 4 < ‖outerPlane i t‖ ^ 2; rw [norm_sq_outerPlane]; norm_num) ?_, ?_⟩
      · have hpos : 0 < c * (55 / 64) := by positivity
        have h55 := Real.sq_sqrt (show (0 : ℝ) ≤ 55 by norm_num)
        have hk : c * (Real.sqrt 55 / 8) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) = c * (55 / 64) := by
          rw [Real.cos_sq_add_sin_sq, div_pow, h55]; ring
        fin_cases i <;> simp [outerPlane, outerCircles] <;> norm_num <;> linarith [hk]
      · refine Prod.ext ?_ ?_ <;> rw [Prod.map_apply]
        · show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord ⟨_, lift (outerPlane i t, 0)⟩ = _
          rw [tangentMap_modelCoord]
          refine Bundle.TotalSpace.ext ((point_outerCircles i t).symm.trans
            (outerCircles.coe_sweep_zero i t).symm) (heq_of_eq ?_)
          show modelCoord (lift (outerPlane i t, 0)) = mfderiv (𝓡 4) (𝓡 4) id _ _
          rw [mfderiv_id, lift_apply]
          simp
          rfl
        · show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) modelCoord ⟨_, lift (_, 0)⟩ = _
          rw [tangentMap_modelCoord, hcoe]
          refine Bundle.TotalSpace.ext ((point_outerCircles i t).symm.trans
            (outerCircles.coe_sweep_zero i t).symm) (heq_of_eq ?_)
          show _ = mfderiv (𝓡 3) (𝓡 4) _ (outerCircles.curve i t) (c • _)
          refine Eq.trans ?_ ((map_smul _ c _).trans
            (congrArg (c • ·) (outerCircles.mfderiv_coe_curve i t))).symm
          show modelCoord ((c • ((Real.sqrt 55 / 8 * outerCircles.sense i) •
              (⟨-Real.sin (outerCircles.sense i * t), Real.cos (outerCircles.sense i * t)⟩ : ℂ))),
              ((0 : ℝ) : ℂ)) = (c • outerCircles.velocity i t : EuclideanSpace ℝ (Fin 4))
          obtain ⟨a0, a1, a2, a3⟩ := modelCoord_apply
            ((c • ((Real.sqrt 55 / 8 * outerCircles.sense i) •
              (⟨-Real.sin (outerCircles.sense i * t), Real.cos (outerCircles.sense i * t)⟩ : ℂ)),
              ((0 : ℝ) : ℂ)))
          ext j
          fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
              a0, a1, a2, a3] <;>
            simp [AxisCircles.velocity, outerCircles]  <;> ring_nf <;> simp
  · rintro _ ⟨_, ⟨i, t, rfl⟩, rfl⟩
    rw [hcoe, tangentMap_coe_outerFraming, hnor]
    refine ⟨_, hmem i t, ?_⟩
    refine Bundle.TotalSpace.ext (hpt i t).symm (heq_of_eq ?_)
    show modelCoord (waistField θ v s₁ s₂ (outerPlane i t, outerCircles.height i)) = _
    have hu : ‖outerPlane i t‖ ^ 2 = 55 / 64 := norm_sq_outerPlane i t
    rw [waistField_of_ge _ _ (by show (3 : ℝ) / 16 ≤ ‖outerPlane i t‖ ^ 2; rw [hu]; norm_num),
      modelField, rimShift, hu, rise_eq_one (by norm_num) (by norm_num),
      rise_eq_one (by norm_num) (by norm_num), outerVec]
    congr 1
    have hside : sideVec v (outerCircles.height i) = v (outerSide i) := by
      fin_cases i <;> simp [sideVec, outerCircles, outerSide] <;> norm_num
    rw [hside]
    simp

/-- The tube as a surface of the slice. -/
theorem exists_tubeSurface : ∃ S : Surface 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
    S.carrier = lift '' modelWindow tubeProfile 1 ∧
      S.boundary = lift '' {q | modelFn tubeProfile 1 q = 0 ∧ modelBound q = 0} ∧
      S.frames = levelFrames (modelFn tubeProfile 1) (modelWindow tubeProfile 1) := by
  have hK := isCompact_modelWindow
  rw [modelWindow_eq] at hK
  obtain ⟨S₀, hc₀, hb₀, hf₀, -⟩ := exists_levelSurface contDiff_modelFn_tube contDiff_modelBound
    (fun q h => fderiv_modelFn_tube_ne_zero h) hK fun q h hb => by
      obtain ⟨hu, -⟩ := edge_flat h hb
      refine ⟨(q.1, 0), by simp [fderiv_modelFn_flat isNeckProfile_tubeProfile 1 (by linarith) h],
        ?_⟩
      have hline := (contDiff_modelBound.differentiable (by simp) q).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q.1
          ).prodMk (hasDerivAt_const 0 q.2)) (by simp)
      have e : (modelBound ∘ fun s : ℝ => ((1 + id s) • q.1, q.2)) = fun s =>
          1 - ((1 + s) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2) := funext fun s => by
        simp only [modelBound, Function.comp_apply, id_eq, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
      rw [e] at hline
      have h2 : HasDerivAt (fun s : ℝ => 1 - ((1 + s) ^ 2 * ‖q.1‖ ^ 2 + q.2 ^ 2))
          (-(2 * ‖q.1‖ ^ 2)) 0 := by
        have := (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
          (‖q.1‖ ^ 2)).add_const (q.2 ^ 2)).const_sub (1 : ℝ)
        simpa using this
      rw [one_smul] at hline
      rw [hline.unique h2]
      linarith
  rw [← modelWindow_eq] at hc₀ hf₀
  exact ⟨S₀, hc₀, hb₀, hf₀⟩

/-- **The tube as a diagram**, framed by a field of the family. -/
theorem exists_tubeDiagram {θ : Bool → ℝ} {v : Bool → ℂ} (hv : HasSideAngles θ v)
    (hv0 : ∀ b, v b ≠ 0) {s : ℝ × ℝ} (hs : s ∈ waistRange) :
    ∃ W : Diagram (fun e : Empty => (e.elim : SphereLink)) (outerLink v hv0),
      W.surface.carrier = modelSheet tubeProfile 1 ∧
      W.surface.boundary = modelSheet tubeProfile 1 ∩ sphere 0 1 ∧
      W.surface.frames = modelFrames tubeProfile 1 ∧
      W.surface.normal = (fun q => (⟨modelCoord (lift q),
        modelCoord (waistField θ v s.1 s.2 q)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 := by
  set G := modelFn tubeProfile 1
  obtain ⟨S₀, hc₀, hb₀, hf₀⟩ := exists_tubeSurface
  set N : Slice → ℂ × ℂ := waistField θ v s.1 s.2
  have hN : ContDiff ℝ ∞ N :=
    (contDiff_waistField θ v).comp (f := fun q : Slice => (s.1, s.2, q))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  obtain ⟨S₁, hc₁, hb₁, hf₁, hn₁⟩ := S₀.exists_field (N := N ∘ proj) (hN.comp proj.contDiff)
    fun p hp hmem => by
      rw [hf₀] at hp
      obtain ⟨q, a, b, hq, hq0, ha, hb, -, rfl⟩ := hp
      obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hmem
      have hN' : N q = lift (x • a + y • b) := by
        rw [map_add, map_smul, map_smul]
        exact (congrArg N (proj_lift q)).symm.trans hxy.symm
      refine code_waistField hv hs hq0 ?_
      show code G q (N q) = 0
      rw [hN', code_apply, proj_lift, height_lift, map_add, map_smul, map_smul, ha, hb]
      simp
      rfl
  obtain ⟨S, hcS, hbS, hfS, hnS⟩ := S₁.exists_image (f := modelCoord) (s := univ)
    uniqueMDiffOn_univ (subset_univ _) modelCoord.contDiff.contMDiff.contMDiffOn
    ((LeftInverse.injective modelInv_modelCoord).injOn) fun p _ => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv, modelCoord.fderiv]
      exact LeftInverse.injective modelInv_modelCoord
  rw [tangentMapWithin_univ] at hfS hnS
  have hcar : S.carrier = modelSheet tubeProfile 1 := by rw [hcS, hc₁, hc₀]; rfl
  have hfr : S.frames = modelFrames tubeProfile 1 := by rw [hfS, hf₁, hf₀]; rfl
  have hnor : S.normal = (fun q => (⟨modelCoord (lift q), modelCoord (N q)⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' modelWindow tubeProfile 1 := by
    rw [hnS, hn₁, hc₀, image_image, image_image]
    refine image_congr fun q _ => ?_
    rw [tangentMap_modelCoord, Function.comp_apply, proj_lift]
  have hedge : ∀ q : Slice, q ∈ modelWindow tubeProfile 1 →
      (‖modelCoord (lift q)‖ = 1 ↔ modelBound q = 0) := fun q _ => by
    rw [modelBound, sub_eq_zero, eq_comm (a := (1 : ℝ)), ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_modelCoord, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbd : S.boundary = modelSheet tubeProfile 1 ∩ sphere 0 1 := by
    rw [hbS, hb₁, hb₀]
    ext y
    constructor
    · rintro ⟨_, ⟨q, ⟨hq, hb⟩, rfl⟩, rfl⟩
      have hw : q ∈ modelWindow tubeProfile 1 := by rw [modelWindow_eq]; exact ⟨hq, hb.ge⟩
      exact ⟨mem_image_of_mem _ (mem_image_of_mem _ hw),
        mem_sphere_zero_iff_norm.2 ((hedge q hw).2 hb)⟩
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hy⟩
      exact mem_image_of_mem _ ⟨q, ⟨hq.1, (hedge q hq).1 (mem_sphere_zero_iff_norm.1 hy)⟩, rfl⟩
  have hX := crosses_standard_outerLink (θ := θ) hv0 s.1 s.2 S hcar hfr hnor hedge
  refine ⟨{
    ball := fun e => e.elim
    surface := S
    disjoint' := fun e => e.elim
    inter_image' := fun e => e.elim
    crosses' := fun e => e.elim
    image_subset' := fun e => e.elim
    carrier_subset' := ?_
    crosses_standard' := hX
    boundary_eq' := ?_ }, hcar, hbd, hfr, hnor⟩
  · rw [hcar]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 hq.2
  · rw [hbd, iUnion_of_empty, union_empty, ← hX.1,
      show range Ball.standard.sphereMap = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 from
        Subtype.range_coe, hcar]

end Lasagna.TwistModel

end
