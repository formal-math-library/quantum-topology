/-
The fan of the upper solid torus of the product of the 2-sphere and the circle, for the upper circle
with a finger.
-/
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Box

/-!
# The fan for the circle with a finger

The diffeomorphism which pushes the finger carries the fan of the upper solid torus of
`Kuperberg.SphereCircle.isFan_upper` to a fan for the circle with the finger, for the same frame
field.  In the box the first vector of the frame points down, and the fan, run away from the
boundary, goes up; this holds before and after the push, as it keeps the height.

## Main results

* `FurtherProofs.KuperbergExponent.isPresented_finger`: the frame is presented by the diagram with
  the finger.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology Real
open Kuperberg Kuperberg.SphereCircle
open Kuperberg.IsPresentedFraming (IsFan fanInversion fanVelocity planeVelocity)
open Kuperberg.Integrals.IsFramedValue (IsPresented)

noncomputable section

namespace FurtherProofs.KuperbergExponent

/-- The differential of the height on a vector of the frame. -/
theorem mfderiv_height_frame (q : Space) (V : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv model 𝓘(ℝ, ℝ) height q (frame q V) : ℝ) =
      turn q V 2 - height q * inner ℝ (q.1 : EuclideanSpace ℝ (Fin 3)) (turn q V) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, u ≠ 0 ∧ proj u = q := ⟨lift q, lift_ne_zero q, proj_lift q⟩
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  set w := ‖u‖ • turn (proj u) V with hw
  have h1 : HasFDerivAt (height ∘ proj)
      ((mfderiv model 𝓘(ℝ, ℝ) height (proj u)).comp (mfderiv (𝓡 3) model proj u) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u := by
    have h := (contMDiff_height.mdifferentiable (by simp) (proj u)).hasMFDerivAt.comp u
      (mdifferentiableAt_proj hu).hasMFDerivAt
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) (fderiv ℝ (fun v => ‖v‖) u) u :=
    ((contDiffAt_norm ℝ hu (n := 1)).differentiableAt (by simp)).hasFDerivAt
  have e1 : ‖u‖ * fderiv ℝ (fun v => ‖v‖) u w = inner ℝ u w := by
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w)
      ((h2.pow 2).unique (hasStrictFDerivAt_norm_sq u).hasFDerivAt)
    simp at h
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      mfderiv model 𝓘(ℝ, ℝ) height (proj u) (mfderiv (𝓡 3) model proj u w) = D := ⟨_, rfl⟩
  have e2 : height (proj u) * fderiv ℝ (fun v => ‖v‖) u w + ‖u‖ * D = w 2 := by
    have h3 : (fun v => (height ∘ proj) v * ‖v‖) =ᶠ[𝓝 u] fun v => v 2 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
      have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      rw [Function.comp_apply, height_proj hv]
      field_simp
    rw [← hD]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w)
      (((h1.fun_mul h2).congr_of_eventuallyEq h3.symm).unique
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)
  rw [frame_proj hu, ← hw]
  refine hD.trans ?_
  have hs : ((proj u).1 : EuclideanSpace ℝ (Fin 3)) = ‖u‖⁻¹ • u := coe_direction hu
  have e3 : fderiv ℝ (fun v => ‖v‖) u w = inner ℝ u (turn (proj u) V) :=
    mul_left_cancel₀ hn (e1.trans (by rw [hw, inner_smul_right]))
  have e4 : w 2 = ‖u‖ * turn (proj u) V 2 := rfl
  rw [hs, inner_smul_left, conj_trivial]
  rw [e3, e4] at e2
  refine mul_left_cancel₀ (M₀ := ℝ) hn ?_
  linear_combination e2 + (height (proj u) * inner ℝ u (turn (proj u) V)) * mul_inv_cancel₀ hn

/-- The radii and the directions of the points of the box. -/
theorem box_facts {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ fingerBox) :
    (∀ u, u ≠ 0 → proj u = box v → 3 < ‖u‖ ∨ ‖u‖ ≤ 9 / 64) ∧
      0 < ((box v).1 : EuclideanSpace ℝ (Fin 3)) 0 ∧
      0 < ((box v).1 : EuclideanSpace ℝ (Fin 3)) 1 ∧ height (box v) ^ 2 ≤ 1 / 25 := by
  obtain ⟨hu, hu', he⟩ := boxUnit_facts
  have h0 : v 0 ∈ Icc (-3 : ℝ) 3 := hv 0
  have h1 : v 1 ∈ Icc (-5 : ℝ) (3 / 2) := hv 1
  have h2 : v 2 ∈ Icc (-(1 / 5) : ℝ) (1 / 5) := hv 2
  have hz : v 2 ^ 2 ≤ 1 / 25 := by nlinarith [h2.1, h2.2]
  have hr := exp_boxUnit_mul_mem.1 (fingerBox_subset hv).2.1.1
  have hr' : Real.exp (boxUnit * v 1) ^ 2 ≤ (8 / 7) ^ 3 := by
    rw [← he, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [h1.2]
  have hn := norm_boxLift_sq v
  have hpos : 0 < ‖boxLift v‖ := norm_pos_iff.2 (boxLift_ne_zero v)
  have hlo : 3 < ‖boxLift v‖ := by
    nlinarith [mul_nonneg (sq_nonneg (7 * Real.exp (boxUnit * v 1))) (sq_nonneg (v 2))]
  have hhi : ‖boxLift v‖ ≤ 9 := by
    have : (7 * Real.exp (boxUnit * v 1)) ^ 2 ≤ 74 := by
      norm_num at hr' ⊢
      nlinarith
    nlinarith [mul_le_mul this (show 1 + v 2 ^ 2 ≤ 26 / 25 by linarith) (by positivity)
      (by norm_num)]
  have hdir : ((box v).1 : EuclideanSpace ℝ (Fin 3)) = ‖boxLift v‖⁻¹ • boxLift v :=
    coe_direction (boxLift_ne_zero v)
  have hπ := Real.pi_gt_three
  refine ⟨fun u hu0 h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := (proj_eq_proj_iff (boxLift_ne_zero v) hu0).1 h.symm
    have hm : (0 : ℝ) < (64 : ℝ) ^ m := zpow_pos (by norm_num) m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    rcases le_or_gt 0 m with h | h
    · have := one_le_zpow₀ (show (1 : ℝ) ≤ 64 by norm_num) h
      left
      nlinarith
    · have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 64 by norm_num) (show m ≤ -1 by omega)
      rw [zpow_neg_one] at this
      right
      nlinarith
  · rw [hdir, PiLp.smul_apply]
    refine mul_pos (inv_pos.2 hpos) (mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)) <;>
      nlinarith [h0.1, h0.2]
  · rw [hdir, PiLp.smul_apply]
    refine mul_pos (inv_pos.2 hpos) (mul_pos (by positivity) (Real.sin_pos_of_mem_Ioo ⟨?_, ?_⟩)) <;>
      nlinarith [h0.1, h0.2]
  · rw [height_box, mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
    nlinarith

/-- The horizontal coefficient of the combing is positive in the box. -/
theorem profileG_nonneg {R y : ℝ} (hR : 3 < R ∨ R ≤ 9 / 64) (hy : 0 ≤ y) : 0 ≤ profileG R y := by
  rcases hR with h | h
  · rw [profileG, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    have hG := modelG_eq (R := R) (by linarith)
    have hq : (0 : ℝ) < fanQ := by norm_num [fanQ]
    split_ifs with h5 h6
    · refine le_of_lt ((pos_iff_pos_of_mul_pos (a := 2 * fanQ * R) ?_).1 (by positivity))
      nlinarith
    · rw [modelG_outer]
      nlinarith
    · exact hy
  · rw [profileG, if_pos (by linarith)]
    exact hy

/-- In the upper half of the box the first vector of the frame points down. -/
theorem combing_box_lt {q : Space} (hq : q ∈ box '' fingerBox) (h0 : 0 ≤ height q) :
    combing q 2 - height q * inner ℝ (q.1 : EuclideanSpace ℝ (Fin 3)) (combing q) < 0 := by
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨hR, hx, hy, -⟩ := box_facts hv
  have hR' := hR _ (lift_ne_zero _) (proj_lift (box v))
  rw [norm_lift] at hR'
  have hs := mem_sphere_zero_iff_norm.1 (box v).1.2
  have hsum := sum_sq_of_norm hs
  have hm := radius_mem (box v)
  have hN : 0 < ‖combVec (radius (box v)) ((box v).1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (combVec_ne_zero ⟨hm.1.le, hm.2⟩ hs))
  have hG := profileG_nonneg hR' hy.le
  rw [combing, inner_smul_right]
  rw [height] at h0 ⊢
  set s := ((box v).1 : EuclideanSpace ℝ (Fin 3))
  have e : combVec (radius (box v)) s 2 - s 2 * inner ℝ s (combVec (radius (box v)) s) =
      -(s 0) - profileG (radius (box v)) (s 1) * s 1 * s 2 := by
    simp [combVec, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination (-(s 2 * profilePhi (radius (box v)) (s 0) (s 1))) * hsum
  have : 0 ≤ profileG (radius (box v)) (s 1) * s 1 * s 2 := by positivity
  rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sub, e]
  exact mul_neg_of_pos_of_neg hN (by linarith)

/-- In the box the lines of the fan of the upper solid torus go up. -/
theorem fanLine_box_pos {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hq : proj u ∈ box '' fingerBox) :
    0 < fanLine (centre 1) u 2 - height (proj u) *
      inner ℝ ((proj u).1 : EuclideanSpace ℝ (Fin 3)) (fanLine (centre 1) u) := by
  obtain ⟨v, hv, e⟩ := hq
  obtain ⟨hR, hx, hy, hz⟩ := box_facts hv
  have hR' := hR u hu e.symm
  rw [e] at hx hy hz
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hs := mem_sphere_zero_iff_norm.1 (proj u).1.2
  have hsum := sum_sq_of_norm hs
  have hus : u = ‖u‖ • ((proj u).1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [proj, coe_direction hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [height] at hz ⊢
  set s := ((proj u).1 : EuclideanSpace ℝ (Fin 3))
  set R := ‖u‖
  have hd : ‖u - centre 1‖ ^ 2 = R ^ 2 + 1 - 2 * R * (-(fanQ * s 0) + fanH * s 1) := by
    rw [hus, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [centre, sq_abs, mul_pow]
    linear_combination R ^ 2 * hsum + fanH_sq_add_fanQ_sq
  have key : fanLine (centre 1) u 2 - s 2 * inner ℝ s (fanLine (centre 1) u) =
      (1 - s 2 ^ 2) * (R ^ 2 + 1) - 2 * R * (-(fanQ * s 0) + fanH * s 1) := by
    have hc : (u - centre 1) 0 = R * s 0 + fanQ ∧ (u - centre 1) 1 = R * s 1 - fanH ∧
        (u - centre 1) 2 = R * s 2 := by
      rw [hus]
      refine ⟨?_, ?_, ?_⟩ <;> simp [centre]
    rw [fanLine, hd]
    generalize u - centre 1 = d at hc
    obtain ⟨d0, d1, d2⟩ := hc
    simp [PiLp.inner_apply, Fin.sum_univ_three, d0, d1, d2]
    linear_combination (2 * R ^ 2 * s 2 ^ 2) * hsum
  rw [key]
  have h1 : s 1 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)]
  have h2 : -(fanQ * s 0) + fanH * s 1 ≤ 1 := by
    norm_num [fanQ, fanH]
    linarith
  rcases hR' with h | h <;> nlinarith

/-- The frame field, pulled back by the diffeomorphism which pushes the finger. -/
def pulledFrame (p : Space) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model p :=
  (frame (fingerMap p)).trans
    (fingerMap.mfderivToContinuousLinearEquiv (by simp) p).symm.toLinearEquiv

/-- The diffeomorphism carries the pulled back frame field to the frame field. -/
theorem frame_fingerMap (p : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    frame (fingerMap p) w = mfderiv model model fingerMap p (pulledFrame p w) :=
  ((fingerMap.mfderivToContinuousLinearEquiv (by simp) p).apply_symm_apply _).symm

/-- The coordinates in the pulled back frame field of a vector given in the frame field. -/
def reframe (p : Space) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (pulledFrame p).symm (frame p w)

/-- The change of coordinates, read with the differential of the diffeomorphism. -/
theorem frame_reframe (p : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    frame (fingerMap p) (reframe p w) = mfderiv model model fingerMap p (frame p w) := by
  rw [frame_fingerMap, reframe, LinearEquiv.apply_symm_apply]

/-- The change of coordinates is continuous. -/
theorem continuous_reframe :
    Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) => reframe q.1 q.2 := by
  have h := isFraming_frame.continuous_symm.comp
    ((ContMDiff.continuous_tangentMap fingerMap.contMDiff (by simp)).comp continuous_frame)
  refine h.congr fun q => ?_
  show (frame (fingerMap q.1)).symm (mfderiv model model fingerMap q.1 (frame q.1 q.2)) = _
  rw [← frame_reframe, LinearEquiv.symm_apply_apply]

/-- The box is closed. -/
theorem isClosed_box : IsClosed (box '' fingerBox) :=
  (isCompact_fingerBox.image (continuous_iff_continuousAt.2 fun v =>
    (isLocalDiffeomorphAt_box v).contMDiffAt.continuousAt)).isClosed

/-- Outside the box the coordinates do not change. -/
theorem reframe_eq_self {p : Space} (hp : p ∉ box '' fingerBox) (w : EuclideanSpace ℝ (Fin 3)) :
    reframe p w = w := by
  have h : ⇑fingerMap =ᶠ[𝓝 p] id := by
    filter_upwards [isClosed_box.isOpen_compl.mem_nhds hp] with q hq
    exact fingerMap_eq_self hq
  have h1 := frame_reframe p w
  rw [h.mfderiv_eq, mfderiv_id] at h1
  exact (frame p).injective ((congrArg (fun q => (frame q (reframe p w) :
    EuclideanSpace ℝ (Fin 3))) (fingerMap_eq_self hp)).symm.trans h1)

/-- The differentials of the height agree. -/
theorem mfderiv_height_reframe (p : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv model 𝓘(ℝ, ℝ) height (fingerMap p) (frame (fingerMap p) (reframe p w)) : ℝ) =
      mfderiv model 𝓘(ℝ, ℝ) height p (frame p w) := by
  have h := mfderiv_comp p (contMDiff_height.mdifferentiable (by simp) (fingerMap p))
    (fingerMap.contMDiff.mdifferentiable (by simp) p)
  rw [show height ∘ fingerMap = height from funext height_fingerMap] at h
  rw [frame_reframe, h]
  rfl

/-- Away from the base point the fan of the upper solid torus nowhere has the direction of the first
vector of the frame. -/
theorem lineUnit_facts (v : EuclideanSpace ℝ (Fin 3)) : ‖lineUnit 1 (1 / 8) v‖ = 1 ∧
    (fan 1 (1 / 8) v ≠ upperCircle 0 1 → lineUnit 1 (1 / 8) v 0 < 1) := by
  have ha : (1 / 8 : ℝ) ∈ Icc (7 / 64 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  have hc := liftFan_ne_centre (Or.inl rfl) ha v
  obtain ⟨m1, m2, m3⟩ := liftFan_mem (Or.inl rfl) ha v
  constructor
  · have hd : 0 < ‖liftFan 1 (1 / 8) v - centre 1‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hc)) 2
    rw [lineUnit, norm_turn_symm, norm_smul, norm_fanLine, norm_inv, Real.norm_eq_abs,
      abs_of_pos hd, inv_mul_cancel₀ hd.ne']
  · intro hv
    rw [← one_mul (lineUnit 1 (1 / 8) v 0), mul_lineUnit_zero]
    refine lineCos_lt_one (Or.inl rfl) ha fun lam hlam => ?_
    have hu := liftFan_ne_zero (Or.inl rfl) ha v
    set u := liftFan 1 (1 / 8) v with hu'
    have hR : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hus : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have hf : fan 1 (1 / 8) v = proj u := rfl
    have hs : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
    have hz : 0 ≤ (‖u‖⁻¹ • u) 2 :=
      mul_nonneg (inv_nonneg.2 hR.le) (show 0 ≤ u 2 by linarith)
    rw [one_smul, hf, hus]
    refine combing_ne_upper ⟨m1, m2.trans (by norm_num)⟩ hs hz (by rw [← hus]; exact hc)
      (fun hb => hv ?_) hlam
    have he : equator (-1) 1 = (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by simp [equator]
    show proj u = circleAt 8 (-1) 1
    rw [hus, hb.2]
    rcases hb.1 with h | h <;> rw [h]
    · rw [circleAt_eight, circleAt, he]
    · rw [circleAt, he]

/-- The diffeomorphism carries the box into itself. -/
theorem fingerMap_mem {p : Space} (hp : p ∈ box '' fingerBox) :
    fingerMap p ∈ box '' fingerBox := by
  by_contra h
  have e : fingerMap p = p := fingerMap.injective (fingerMap_eq_self h)
  exact h (e.symm ▸ hp)

/-- Away from the base point the fan, pushed by the diffeomorphism, nowhere has the direction of
the first vector of the frame. -/
theorem reframe_lineUnit_lt {v : EuclideanSpace ℝ (Fin 3)}
    (hv : fan 1 (1 / 8) v ≠ upperCircle 0 1) :
    reframe (fan 1 (1 / 8) v) (lineUnit 1 (1 / 8) v) 0 <
      ‖reframe (fan 1 (1 / 8) v) (lineUnit 1 (1 / 8) v)‖ := by
  obtain ⟨hn, hlt⟩ := lineUnit_facts v
  have ha : (1 / 8 : ℝ) ∈ Icc (7 / 64 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  by_cases hp : fan 1 (1 / 8) v ∈ box '' fingerBox
  · have hu := liftFan_ne_zero (Or.inl rfl) ha v
    have hd : 0 < (‖liftFan 1 (1 / 8) v - centre 1‖ ^ 2)⁻¹ := inv_pos.2
      (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (liftFan_ne_centre (Or.inl rfl) ha v))) 2)
    have hh : 0 ≤ height (fan 1 (1 / 8) v) := by
      rw [fan, height_proj hu]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by
        simpa using (liftFan_mem (Or.inl rfl) ha v).2.2)
    have h1 := fanLine_box_pos hu hp
    have h2 := combing_box_lt (fingerMap_mem hp) (by rwa [height_fingerMap])
    have h3 := mfderiv_height_reframe (fan 1 (1 / 8) v) (lineUnit 1 (1 / 8) v)
    rw [mfderiv_height_frame, mfderiv_height_frame] at h3
    by_contra hc
    set r := reframe (fan 1 (1 / 8) v) (lineUnit 1 (1 / 8) v)
    have hr0 : inner ℝ r (EuclideanSpace.single 0 (1 : ℝ)) = ‖r‖ *
        ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ := by
      simpa [EuclideanSpace.inner_single_right] using
        le_antisymm ((le_abs_self _).trans (PiLp.norm_apply_le r 0)) (not_lt.1 hc)
    have hr := inner_eq_norm_mul_iff_real.1 hr0
    rw [PiLp.norm_single, norm_one, one_smul] at hr
    rw [hr, map_smul, turn_single_zero, lineUnit, LinearEquiv.apply_symm_apply, inner_smul_right,
      inner_smul_right, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h3
    refine (mul_pos hd h1).not_ge ?_
    refine le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg r) h2.le)
    rw [mul_sub, mul_sub, mul_left_comm, mul_left_comm ‖r‖]
    exact h3.symm
  · rw [reframe_eq_self hp, hn]
    exact hlt hv

/-- On the surface the third direction of the box is the normal of the frame. -/
theorem mfderiv_box_single {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    (mfderiv (𝓡 3) model box v (EuclideanSpace.single 2 1) : EuclideanSpace ℝ (Fin 3)) =
      frame (box v) ((turn (box v)).symm (EuclideanSpace.single 2 1)) := by
  have h : mfderiv (𝓡 3) model box v = _ := mfderiv_comp v
    (mdifferentiableAt_proj (boxLift_ne_zero v)) (hasFDerivAt_boxLift v).1.mdifferentiableAt
  have hn : ‖boxLift v‖ = 7 * Real.exp (boxUnit * v 1) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_boxLift_sq, hv]
    ring
  have h' := frame_proj (boxLift_ne_zero v) ((turn (box v)).symm (EuclideanSpace.single 2 1))
  rw [show proj (boxLift v) = box v from rfl, LinearEquiv.apply_symm_apply, hn] at h'
  refine Eq.trans ?_ h'.symm
  rw [h, mfderiv_eq_fderiv]
  refine congrArg (mfderiv (𝓡 3) model proj (boxLift v)) (((hasFDerivAt_boxLift v).2 _).trans ?_)
  congr 1
  ext i
  fin_cases i <;> simp [hv]

/-- On the surface the change of coordinates keeps the normal. -/
theorem reframe_normal {p : Space} (hp : height p = 0) :
    reframe p ((turn p).symm (EuclideanSpace.single 2 1)) =
      (turn (fingerMap p)).symm (EuclideanSpace.single 2 1) := by
  by_cases hb : p ∈ box '' fingerBox
  · obtain ⟨v, hv, rfl⟩ := hb
    have hv2 : v 2 = 0 := by
      rw [height_box] at hp
      exact (mul_eq_zero.1 hp).resolve_left (by positivity)
    obtain ⟨w, hw2, hw, h⟩ := exists_mfderiv_fingerMap hv hv2
    refine (frame (fingerMap (box v))).injective ((frame_reframe _ _).trans ?_)
    rw [mfderiv_box_single hv2, mfderiv_box_single hw2] at h
    exact h.trans (congrArg (fun q => (frame q ((turn q).symm (EuclideanSpace.single 2 1)) :
      EuclideanSpace ℝ (Fin 3))) hw.symm)
  · rw [reframe_eq_self hb, fingerMap_eq_self hb]

/-- The image of the normal is orthogonal to the surface in the metric of the pulled back frame
field. -/
theorem inner_normal_eq_zero {c : ℝ → Space} (hc : ContMDiff 𝓘(ℝ, ℝ) model ∞ c)
    (hh : ∀ t, height (c t) = 0) {p : Space} (hp : c 0 = p) :
    inner ℝ ((turn (fingerMap p)).symm (EuclideanSpace.single 2 1))
      ((pulledFrame p).symm (mfderiv 𝓘(ℝ, ℝ) model c 0 (1 : ℝ))) = 0 := by
  subst hp
  set X : TangentSpace model (c 0) := mfderiv 𝓘(ℝ, ℝ) model c 0 (1 : ℝ)
  have hX : (mfderiv model 𝓘(ℝ, ℝ) height (c 0) X : ℝ) = 0 := by
    have h := mfderiv_comp (0 : ℝ) (contMDiff_height.mdifferentiable (by simp) (c 0))
      (hc.mdifferentiable (by simp) 0)
    rw [show height ∘ c = fun _ => (0 : ℝ) from funext hh, mfderiv_const] at h
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h).symm
  have hV := mfderiv_height_reframe (c 0) ((frame (c 0)).symm X)
  rw [mfderiv_height_frame, LinearEquiv.apply_symm_apply, hX, height_fingerMap, hh, zero_mul,
    sub_zero] at hV
  rw [← inner_turn (fingerMap (c 0)), LinearEquiv.apply_symm_apply,
    EuclideanSpace.inner_single_left]
  rw [reframe, LinearEquiv.apply_symm_apply] at hV
  exact mul_eq_zero_of_right _ hV

/-- The velocities of a fan in the two frame fields. -/
theorem fanVelocity_pulledFrame (Θ : EuclideanSpace ℝ (Fin 3) → Space)
    (x : EuclideanSpace ℝ (Fin 3)) : fanVelocity (I := model) pulledFrame Θ x =
      reframe (Θ x) (fanVelocity (I := model) frame Θ x) := by
  rw [fanVelocity, fanVelocity, reframe, LinearEquiv.apply_symm_apply]

/-- The velocities of a fan on the plane in the two frame fields. -/
theorem planeVelocity_pulledFrame (Θ : EuclideanSpace ℝ (Fin 3) → Space)
    (x : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 2)) :
    planeVelocity (I := model) pulledFrame Θ x w =
      reframe (Θ x) (planeVelocity (I := model) frame Θ x w) := by
  rw [reframe]
  exact congrArg (pulledFrame (Θ x)).symm ((frame (Θ x)).apply_symm_apply _).symm

/-- A point of the boundary plane is a limit of points of the open half space. -/
theorem neBot_nhdsWithin_half {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    (𝓝[{v : EuclideanSpace ℝ (Fin 3) | 0 < 1 * v 2}] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1) (𝓝[>] 0)
      (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [hx] using ht

/-- The fan of the upper solid torus is also a fan for the pulled back frame field. -/
theorem isFan_pulledFrame :
    IsFan (I := model) pulledFrame upperBody lowerBody upperCircle 1
      (fun q => indexChart (!₂[0, 1 / 2, 0] + q)) (fan 1 (1 / 8)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := isFan_upper
  have ha : (1 / 8 : ℝ) ∈ Icc (7 / 64 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  have hsmul : ∀ (p : Space) (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      reframe p (c • w) = c • reframe p w := fun p c w => by
    rw [reframe, map_smul, map_smul, reframe]
  have hinj : ∀ p : Space, Function.Injective (reframe p) := fun p =>
    (pulledFrame p).symm.injective.comp (frame p).injective
  set r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    reframe (fan 1 (1 / 8) v) (lineUnit 1 (1 / 8) v) with hr
  have hr0 : ∀ v, 0 < ‖r v‖ := fun v => norm_pos_iff.2 fun h => by
    have h' := hinj _ (h.trans ((hsmul _ 0 0).trans (zero_smul ℝ _)).symm)
    have := (lineUnit_facts v).1
    rw [h'] at this
    simp at this
  have hvel : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < 1 * v 2 → ∃ k : ℝ, 0 < k ∧
      fanVelocity (I := model) pulledFrame (fan 1 (1 / 8)) v = k • r v := fun v hv => by
    obtain ⟨k, hk, hF, -⟩ := fanVelocity_fan (Or.inl rfl) ha hv
    refine ⟨k, hk, ?_⟩
    rw [fanVelocity_pulledFrame, hF, hsmul]
  have hbase : ∀ᶠ q in 𝓝 (upperCircle 0 1), pulledFrame q = frame q := by
    filter_upwards [isClosed_box.isOpen_compl.mem_nhds (show upperCircle 0 1 ∉ box '' fingerBox by
      rintro ⟨v, hv, e⟩
      have h := (box_facts hv).2.1
      rw [e, upperCircle, (circleAt_eq (by norm_num) (by norm_num) 1).1] at h
      norm_num [equator] at h)] with q hq
    exact LinearEquiv.ext fun w =>
      ((pulledFrame q).symm_apply_eq.1 (reframe_eq_self hq w)).symm
  refine ⟨h1, h2, h3, h4, h5, h6, fun v hv => ?_, fun x hx2 hx => ?_,
    fun j => (h9 j).congr h1 (Subsingleton.elim j 0 ▸ hbase)⟩
  · obtain ⟨k, hk, hF⟩ := hvel v hv
    have hb : fan 1 (1 / 8) v ≠ upperCircle 0 1 := by
      have := proj_liftFan_ne_circleAt (ρ := -1) (Or.inl rfl) (by norm_num) ha
        (v := v) (by rw [one_mul] at hv; exact hv.ne')
      rw [← circleAt_eight] at this
      exact this
    rw [hF, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact mul_lt_mul_of_pos_left (reframe_lineUnit_lt hb) hk
  · have hrc : Continuous r := Continuous.comp
      (g := fun q : Space × EuclideanSpace ℝ (Fin 3) => reframe q.1 q.2)
      (f := fun v => (fan 1 (1 / 8) v, lineUnit 1 (1 / 8) v)) continuous_reframe
      ((continuous_fan (Or.inl rfl) ha).prodMk (continuous_lineUnit (Or.inl rfl) ha))
    refine ⟨‖r x‖⁻¹ • r x, ?_, ?_, fun c hc hmem hc0 => ?_, fun hS => ?_⟩
    · have hc : Continuous fun v => ‖r v‖⁻¹ • r v := (hrc.norm.inv₀ fun v => (hr0 v).ne').smul hrc
      refine ((hc.tendsto x).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨k, hk, hF⟩ := hvel v hv
      rw [hF, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul, mul_inv, mul_comm k⁻¹,
        mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
    · rw [one_mul, PiLp.smul_apply, smul_eq_mul, inv_mul_lt_iff₀ (hr0 x), mul_one]
      exact reframe_lineUnit_lt (hx 0)
    · have hh : ∀ t, height (c t) = 0 := fun t => le_antisymm (hmem t).2 (hmem t).1
      have hp : height (fan 1 (1 / 8) x) = 0 := hc0 ▸ hh 0
      have hu := liftFan_ne_zero (Or.inl rfl) ha x
      have hl : lineUnit 1 (1 / 8) x =
          (turn (fan 1 (1 / 8) x)).symm (EuclideanSpace.single 2 1) := by
        have hu2 : liftFan 1 (1 / 8) x 2 = 0 := by
          rw [fan, height_proj hu] at hp
          exact (mul_eq_zero.1 hp).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hu))
        have hd : ‖liftFan 1 (1 / 8) x - centre 1‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (liftFan_ne_centre (Or.inl rfl) ha x)))
        have hc2 : (liftFan 1 (1 / 8) x - centre 1) 2 = 0 := by
          rw [PiLp.sub_apply, hu2]
          simp [centre]
        rw [lineUnit, fanLine, hc2, mul_zero, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hd,
          one_smul]
      have hrx : r x = (turn (fingerMap (fan 1 (1 / 8) x))).symm (EuclideanSpace.single 2 1) := by
        rw [← reframe_normal hp, ← hl]
      rw [hrx, norm_turn_symm, PiLp.norm_single, norm_one, inv_one, one_smul]
      exact inner_normal_eq_zero hc hh hc0
    · obtain ⟨ν, hν, -, -, hdisc⟩ := h8 x hx2 hx
      have := neBot_nhdsWithin_half hx2
      have hνl := tendsto_nhds_unique hν (tendsto_fanVelocity (Or.inl rfl) ha x)
      obtain ⟨hC, hT⟩ := hdisc hS
      refine ⟨hC, fun w s hw => hT w (s * ‖r x‖⁻¹) (hinj (fan 1 (1 / 8) x) ?_)⟩
      rw [hνl, hsmul, mul_smul, ← planeVelocity_pulledFrame]
      exact hw

/-- The upper circle with a finger over the lower circle. -/
def fingerCircle : Fin 1 → Circle → Space := fun i z => fingerMap (upperCircle i z)

/-- The diffeomorphism is the identity around the singularity of index `2`. -/
theorem fingerMap_indexChart {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    fingerMap (indexChart v) = indexChart v := by
  refine fingerMap_eq_self ?_
  rintro ⟨w, hw, e⟩
  obtain ⟨-, -, h⟩ := indexLin_band (x := v) (by nlinarith [norm_nonneg v])
  obtain ⟨h1, h2⟩ := h hv
  rw [indexChart, boxChart_eq hv] at e
  rcases (box_facts hw).1 _ (norm_pos_iff.1 (by linarith)) e.symm with h | h <;> linarith

/-- **The frame is presented by the diagram with the finger.** -/
theorem isPresented_finger :
    IsPresented orientation frame lowerBody upperBody lowerCircle fingerCircle := by
  obtain ⟨hc, hi, hp, hs⟩ := isSurfaceChart_boxChart isBox_indexLin
  have himage : ∀ P : ℝ → Prop, fingerMap '' {p | P (height p)} = {p | P (height p)} := by
    intro P
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      show P (height (fingerMap q))
      rwa [height_fingerMap]
    · intro h
      refine ⟨fingerMap.symm p, ?_, fingerMap.apply_symm_apply p⟩
      show P (height (fingerMap.symm p))
      rwa [← height_fingerMap, fingerMap.apply_symm_apply]
  have hfan : IsFan (I := model) frame upperBody lowerBody fingerCircle 1
      (fun q => indexChart (!₂[0, 1 / 2, 0] + q)) (fingerMap ∘ fan 1 (1 / 8)) := by
    have h := isFan_pulledFrame.map_diffeomorph fingerMap frame_fingerMap
    rw [upperBody, lowerBody, himage (0 ≤ ·), himage (· ≤ 0)] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine ⟨h1, h2, h3, h4, h5, fun v hv hv' => (h6 v hv hv').trans (fingerMap_indexChart ?_), h7⟩
    have hT : ‖(!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp
    have hi : ‖fanInversion v‖ ≤ 1 / 2 := by
      rw [fanInversion, norm_smul, hT, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
      have : 0 < ‖v‖ := by linarith
      field_simp
      linarith
    have hn : ‖(!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    exact (norm_add_le _ _).trans (by rw [hn]; linarith)
  refine ⟨indexChart, hc, hi, hp, fun v => ?_, fun v hv i z => ?_, fun v hv => frame_indexChart hv,
    ⟨_, hfan⟩, ⟨_, isFan_lower⟩⟩
  · constructor
    · show height (indexChart v) ≤ 0 ↔ v 2 ≤ 0
      rw [← sign_nonpos_iff, ← sign_nonpos_iff (a := v 2)]
      exact iff_of_eq (congrArg (· ≤ 0) (hs v))
    · show 0 ≤ height (indexChart v) ↔ 0 ≤ v 2
      rw [← sign_nonneg_iff, ← sign_nonneg_iff (a := v 2)]
      exact iff_of_eq (congrArg (0 ≤ ·) (hs v))
  · refine ⟨(indexChart_ne_circle hv i z).1, fun h => (indexChart_ne_circle hv i z).2 ?_⟩
    exact fingerMap.injective ((fingerMap_indexChart hv).trans h)

end FurtherProofs.KuperbergExponent
