/-
Charts of the product of the 2-sphere and the circle which straighten the surface.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Diagram
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Charts on the surface

A smooth injective map of `ℝ³` into a ball, which is the identity near the closed unit ball,
followed by an affine map and the covering map, gives charts of the product of the 2-sphere and
the circle which straighten the surface and are affine on the closed unit ball.

## Main results

* `Kuperberg.SphereCircle.isSurfaceChart_boxChart`: these maps are surface charts.
* `Kuperberg.SphereCircle.frame_symm_boxChart`: their differential in the frame on the unit
  ball.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module

namespace Kuperberg.SphereCircle

/-- The squared denominator of the squashing map at the squared length `t`. -/
noncomputable def squashDen (t : ℝ) : ℝ := 1 + 3 / 5 * t * expNegInvGlue (t - 11 / 10)

/-- The squashing map of `ℝ³` into the ball of squared radius `3`. -/
noncomputable def squash (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (√(squashDen (‖w‖ ^ 2)))⁻¹ • w

/-- The denominator is at least one. -/
theorem one_le_squashDen {t : ℝ} (ht : 0 ≤ t) : 1 ≤ squashDen t :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (expNegInvGlue.nonneg _))

/-- Up to the squared length `11/10` the denominator is one. -/
theorem squashDen_eq_one {t : ℝ} (ht : t ≤ 11 / 10) : squashDen t = 1 := by
  rw [squashDen, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- An exponential above a line. -/
theorem line_lt_exp (r : ℝ) (hr : 0 ≤ r) : 1 + 11 / 10 * r < 129 / 100 * Real.exp (r / 2) := by
  have h1 : (1 + 3 / 11 + (3 / 11) ^ 2 / 2) ≤ Real.exp (3 / 11 : ℝ) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h2 : (1.71 : ℝ) ≤ Real.exp (6 / 11 : ℝ) := by
    rw [show (6 / 11 : ℝ) = 3 / 11 + 3 / 11 by norm_num, Real.exp_add]
    nlinarith
  have h3 : Real.exp (6 / 11 : ℝ) * (r / 2 - 6 / 11 + 1) ≤ Real.exp (r / 2) := by
    rw [show r / 2 = 6 / 11 + (r / 2 - 6 / 11) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (r / 2 - 6 / 11)]
  have h4 : 1.71 * (r / 2 - 6 / 11 + 1) ≤ Real.exp (6 / 11 : ℝ) * (r / 2 - 6 / 11 + 1) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

/-- The derivative of the denominator. -/
theorem hasDerivAt_squashDen (t : ℝ) :
    HasDerivAt squashDen
      (3 / 5 * expNegInvGlue (t - 11 / 10) +
        3 / 5 * t * (((t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10))) t := by
  have hg : ∀ x, HasDerivAt expNegInvGlue ((x⁻¹) ^ 2 * expNegInvGlue x) x := fun x => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have h : HasDerivAt (fun s => expNegInvGlue (s - 11 / 10))
      (((t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10)) t :=
    HasDerivAt.comp_sub_const t (11 / 10) (hg (t - 11 / 10))
  unfold squashDen
  refine ((((hasDerivAt_id t).const_mul (3 / 5 : ℝ)).fun_mul h).const_add 1).congr_deriv ?_
  simp only [id]
  ring

/-- The squashed squared length `t / squashDen t` has a positive derivative. -/
theorem squash_deriv_pos (t : ℝ) :
    0 < squashDen t - t * (3 / 5 * expNegInvGlue (t - 11 / 10) +
      3 / 5 * t * (((t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10))) := by
  have e : squashDen t - t * (3 / 5 * expNegInvGlue (t - 11 / 10) +
      3 / 5 * t * (((t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10))) =
      1 - 3 / 5 * ((t * (t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10)) := by
    rw [squashDen]
    ring
  rw [e]
  rcases le_or_gt t (11 / 10) with h | h
  · simp [expNegInvGlue.zero_of_nonpos (show t - 11 / 10 ≤ 0 by linarith)]
  set s := t - 11 / 10 with hs
  have hs0 : 0 < s := by linarith
  set r := s⁻¹ with hr
  have hts : t * r = 1 + 11 / 10 * r := by
    rw [show t = s + 11 / 10 by linarith, add_mul, hr, mul_inv_cancel₀ hs0.ne']
  have hg : expNegInvGlue s = Real.exp (-r) := by simp [expNegInvGlue, hs0.not_ge, hr]
  have hr0 : 0 ≤ r := (inv_pos.2 hs0).le
  have h1 : (1 + 11 / 10 * r) ^ 2 ≤ (129 / 100 * Real.exp (r / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (line_lt_exp r hr0).le 2
  have h2 : Real.exp (r / 2) ^ 2 * Real.exp (-r) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hts, hg]
  nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r)).le]

/-- Up to the squared length `11/10` the map is the identity. -/
theorem squash_eq_self {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ^ 2 ≤ 11 / 10) : squash w = w := by
  rw [squash, squashDen_eq_one hw, Real.sqrt_one, inv_one, one_smul]

/-- The squared length of the image. -/
theorem norm_squash_sq (w : EuclideanSpace ℝ (Fin 3)) :
    ‖squash w‖ ^ 2 = ‖w‖ ^ 2 / squashDen (‖w‖ ^ 2) := by
  have hD : 0 < squashDen (‖w‖ ^ 2) :=
    zero_lt_one.trans_le (one_le_squashDen (sq_nonneg _))
  rw [squash, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hD.le,
    inv_mul_eq_div]

/-- The image lies in the ball of squared radius `3`. -/
theorem norm_squash_sq_le (w : EuclideanSpace ℝ (Fin 3)) : ‖squash w‖ ^ 2 ≤ 3 := by
  rw [norm_squash_sq]
  set t := ‖w‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  rw [div_le_iff₀ (zero_lt_one.trans_le (one_le_squashDen ht))]
  rcases le_or_gt t 3 with h | h
  · linarith [one_le_squashDen ht]
  have hs : 19 / 10 ≤ t - 11 / 10 := by linarith
  have hg : 5 / 9 ≤ expNegInvGlue (t - 11 / 10) := by
    rw [expNegInvGlue, if_neg (by linarith)]
    have hr : (t - 11 / 10)⁻¹ ≤ 10 / 19 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    have h1 : (5 / 9 : ℝ) ≤ Real.exp (-(10 / 57 : ℝ)) ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - 10 / 57 by norm_num)
        (by linarith [Real.add_one_le_exp (-(10 / 57 : ℝ))]) 3)
    rw [← Real.exp_nat_mul] at h1
    exact h1.trans (Real.exp_le_exp.2 (by push_cast; linarith))
  rw [squashDen]
  nlinarith

/-- The map is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => squashDen (‖w‖ ^ 2) := by
    unfold squashDen
    exact contDiff_const.add (((contDiff_const.mul (contDiff_norm_sq ℝ))).mul
      (expNegInvGlue.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)))
  have hp : ∀ w : EuclideanSpace ℝ (Fin 3), 0 < squashDen (‖w‖ ^ 2) := fun w =>
    zero_lt_one.trans_le (one_le_squashDen (sq_nonneg _))
  exact ((h.sqrt fun w => (hp w).ne').inv fun w => (Real.sqrt_pos.2 (hp w)).ne').smul contDiff_id

/-- The squashing map is injective. -/
theorem squash_injective : Function.Injective squash := by
  intro v w h
  have hm : StrictMonoOn (fun t => t / squashDen t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht => ?_
    · exact continuousOn_id.div (fun t _ => (hasDerivAt_squashDen t).continuousAt.continuousWithinAt)
        fun t ht => (zero_lt_one.trans_le (one_le_squashDen ht)).ne'
    · rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt ht
      have hD := zero_lt_one.trans_le (one_le_squashDen ht')
      have hd := (hasDerivAt_id t).fun_div (hasDerivAt_squashDen t) hD.ne'
      simp only [id] at hd
      rw [hd.deriv, one_mul]
      exact div_pos (squash_deriv_pos t) (pow_pos hD 2)
  have e : ‖v‖ ^ 2 = ‖w‖ ^ 2 := hm.injOn (mem_Ici.2 (sq_nonneg _)) (mem_Ici.2 (sq_nonneg _)) (by
    show ‖v‖ ^ 2 / _ = ‖w‖ ^ 2 / _
    rw [← norm_squash_sq, ← norm_squash_sq, h])
  rw [squash, squash, e] at h
  exact smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.2
    (zero_lt_one.trans_le (one_le_squashDen (sq_nonneg _)))).ne') h

/-- The differential of the squashing map is injective. -/
theorem injective_fderiv_squash (w : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ squash w) := by
  set t := ‖w‖ ^ 2 with ht
  have hD : 0 < squashDen t := zero_lt_one.trans_le (one_le_squashDen (sq_nonneg _))
  have hq : 0 < √(squashDen t) := Real.sqrt_pos.2 hD
  set d := 3 / 5 * expNegInvGlue (t - 11 / 10) +
    3 / 5 * t * (((t - 11 / 10)⁻¹) ^ 2 * expNegInvGlue (t - 11 / 10))
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (√(squashDen (‖v‖ ^ 2)))⁻¹)
      ((-(d / (2 * √(squashDen t))) / √(squashDen t) ^ 2) • (2 • innerSL ℝ w)) w :=
    HasDerivAt.comp_hasFDerivAt (f := fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) w
      (h₂ := fun s : ℝ => (√(squashDen s))⁻¹)
      (((hasDerivAt_squashDen t).sqrt hD.ne').fun_inv hq.ne')
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 : HasFDerivAt squash _ w := h1.fun_smul (hasFDerivAt_id w)
  rw [h2.fderiv, injective_iff_map_eq_zero]
  intro x hx
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, coe_innerSL_apply, two_smul, smul_eq_mul] at hx
  have hi := congrArg (fun y => inner ℝ w y) hx
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
    ← ht] at hi
  have hwx : inner ℝ w x = 0 := by
    have hsq := Real.sq_sqrt hD.le
    field_simp at hi
    have h : inner ℝ w x * (squashDen t - t * d) = 0 := by
      linear_combination hi / 2 + (-(inner ℝ w x)) * hsq
    exact (mul_eq_zero.1 h).resolve_right (squash_deriv_pos t).ne'
  rw [hwx] at hx
  simpa [ht ▸ hq.ne'] using hx

/-- The differential of the squashing map preserves orientation. -/
theorem det_fderiv_squash_pos (w : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ squash w).det := by
  have hc : Continuous fun v => (fderiv ℝ squash v).det :=
    ContinuousLinearMap.continuous_det.comp (contDiff_squash.continuous_fderiv (by simp))
  have hne : ∀ v, (fderiv ℝ squash v).det ≠ 0 := fun v h => by
    have hb := injective_fderiv_squash v
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 hb)
  have h0 : (fderiv ℝ squash 0).det = 1 := by
    have e : squash =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with v hv
      exact squash_eq_self (by nlinarith [mem_ball_zero_iff.1 hv, norm_nonneg v])
    rw [e.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  rcases lt_or_gt_of_ne (hne w) with h | h
  · exfalso
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ w) (mem_univ 0)
      hc.continuousOn (continuousOn_const (c := (0 : ℝ))) h.le (by rw [h0]; exact zero_le_one)
    exact hne v hv
  · exact h

/-- On the closed unit ball the differential of the squashing map is the identity. -/
theorem fderiv_squash_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ squash w x = x := by
  have e : squash =ᶠ[𝓝 w] id := by
    filter_upwards [(continuous_norm.pow 2).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖w‖ ^ 2 < 11 / 10 by nlinarith [norm_nonneg w]))] with v hv
    exact squash_eq_self (le_of_lt hv)
  rw [e.fderiv_eq, fderiv_id]
  rfl

/-! ### Charts from affine maps -/

/-- The chart with the centre `c` and the linear map `T`. -/
noncomputable def boxChart (c : EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) : Space :=
  proj (c + T (squash w))

variable {c : EuclideanSpace ℝ (Fin 3)}
  {T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} {r μ : ℝ}

/-- The conditions on the centre and the linear map: positive determinant, the surface goes to
itself, and the ball of squared radius `3` goes to a shell of ratio below `64`. -/
def IsBox (c : EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (r μ : ℝ) : Prop :=
  0 < T.det ∧ 0 < μ ∧ c 2 = 0 ∧ (∀ x, T x 2 = μ * x 2) ∧
    ∀ x, ‖x‖ ^ 2 ≤ 3 → r < ‖c + T x‖ ∧ ‖c + T x‖ < 64 * r ∧ 0 < r

/-- The lifted chart does not vanish. -/
theorem IsBox.ne_zero (h : IsBox c T r μ) (w : EuclideanSpace ℝ (Fin 3)) :
    c + T (squash w) ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := h.2.2.2.2 _ (norm_squash_sq_le w)
  exact norm_pos_iff.1 (by linarith)

/-- The differential of the lifted chart. -/
theorem hasFDerivAt_lifted (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun v => c + T (squash v)) (T.comp (fderiv ℝ squash w)) w :=
  (T.hasFDerivAt.comp w (contDiff_squash.differentiable (by simp) w).hasFDerivAt).const_add c

/-- The differential of the chart. -/
theorem IsBox.mfderiv_boxChart (h : IsBox c T r μ) (w x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) model (boxChart c T) w x =
      (mfderiv (𝓡 3) model proj (c + T (squash w)) (T (fderiv ℝ squash w x)) :
        EuclideanSpace ℝ (Fin 3)) := by
  have h' : mfderiv (𝓡 3) model (boxChart c T) w = _ :=
    mfderiv_comp (g := proj) w (mdifferentiableAt_proj (h.ne_zero w))
      (hasFDerivAt_lifted w).differentiableAt.mdifferentiableAt
  rw [h', mfderiv_eq_fderiv, (hasFDerivAt_lifted w).fderiv]
  rfl

/-- These maps are charts which straighten the surface. -/
theorem isSurfaceChart_boxChart (h : IsBox c T r μ) :
    IsSurfaceChart orientation height (boxChart c T) := by
  obtain ⟨hdet, hμ, hc, hT2, hr⟩ := h
  have hne := IsBox.ne_zero ⟨hdet, hμ, hc, hT2, hr⟩
  have hTinj : Function.Injective T := LinearMap.ker_eq_bot.1 (by
    by_contra hk
    exact hdet.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
  refine ⟨fun w => ?_, fun v w e => ?_, fun w => ?_, fun w => ?_⟩
  · exact ContMDiffAt.comp (g := proj) w (contMDiffAt_proj (hne w))
      (contDiff_const.add (T.contDiff.comp contDiff_squash)).contMDiff.contMDiffAt
  · obtain ⟨a1, a2, -⟩ := hr _ (norm_squash_sq_le v)
    obtain ⟨b1, b2, -⟩ := hr _ (norm_squash_sq_le w)
    exact squash_injective (hTinj (add_left_cancel
      (eq_of_proj_eq (hne v) (hne w) e (by linarith) (by linarith))))
  · have hd : 0 < (T.comp (fderiv ℝ squash w)).det := by
      show 0 < LinearMap.det (T.toLinearMap ∘ₗ (fderiv ℝ squash w).toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos hdet (det_fderiv_squash_pos w)
    let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearEquiv.ofBijective (T.comp (fderiv ℝ squash w)).toLinearMap
        ⟨hTinj.comp (injective_fderiv_squash w), (LinearMap.injective_iff_surjective
          (f := (T.comp (fderiv ℝ squash w)).toLinearMap)).1
            (hTinj.comp (injective_fderiv_squash w))⟩
    have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
        ((Manifold.Orientation.euclidean 3).toFun 0) =
        (Manifold.Orientation.euclidean 3).toFun 0 :=
      (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2 hd
    refine ⟨A.trans (projTangent _ (hne w)), fun v => ?_, ?_⟩
    · exact (IsBox.mfderiv_boxChart ⟨hdet, hμ, hc, hT2, hr⟩ w v).symm
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      refine (Manifold.Orientation.map_trans_apply _ _ _).trans ?_
      exact (congrArg _ hA).trans (map_projTangent (hne w))
  · have h2 : height (boxChart c T w) =
        (‖c + T (squash w)‖⁻¹ * μ * (√(squashDen (‖w‖ ^ 2)))⁻¹) * w 2 := by
      rw [boxChart, height_proj (hne w), PiLp.add_apply, hc, zero_add, hT2]
      simp [squash]
      ring
    have hp : 0 < ‖c + T (squash w)‖⁻¹ * μ * (√(squashDen (‖w‖ ^ 2)))⁻¹ :=
      mul_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 (hne w))) hμ) (inv_pos.2 (Real.sqrt_pos.2
        (zero_lt_one.trans_le (one_le_squashDen (sq_nonneg _)))))
    rw [h2, sign_mul, sign_pos hp, one_mul]

/-- On the closed unit ball the chart is affine. -/
theorem boxChart_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 1) :
    boxChart c T w = proj (c + T w) := by
  rw [boxChart, squash_eq_self (by nlinarith [norm_nonneg w])]

/-- On the closed unit ball the first frame coordinate of a direction of the chart is the
product of the combing with its image, divided by the radius. -/
theorem IsBox.frame_symm_boxChart (h : IsBox c T r μ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ ≤ 1) (x : EuclideanSpace ℝ (Fin 3)) :
    (frame (boxChart c T w)).symm (mfderiv (𝓡 3) model (boxChart c T) w x) 0 =
      ‖c + T w‖⁻¹ * inner ℝ (combing (proj (c + T w))) (T x) := by
  have hs : squash w = w := squash_eq_self (by nlinarith [norm_nonneg w])
  have hu := h.ne_zero w
  have h1 : (frame (boxChart c T w)).symm (mfderiv (𝓡 3) model (boxChart c T) w x) =
      (turn (proj (c + T (squash w)))).symm (‖c + T (squash w)‖⁻¹ • T x) := by
    refine (congrArg (frame (boxChart c T w)).symm ((h.mfderiv_boxChart w x).trans ?_)).trans
      (frame_symm_mfderiv hu _)
    rw [fderiv_squash_eq hw]
  rw [h1, turn_symm_apply_zero, inner_smul_right, hs]

end Kuperberg.SphereCircle
