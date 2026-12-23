/-
A twist of the torus of a stabilisation that fixes the coordinate at the puncture.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Handle
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.StepSlope
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# The twist of a handle

The first angle of the torus is increased by an angle that rises by a whole turn within `π / 2` of
the second angle `0`, and the result is shifted by a diffeomorphism of the circle that fixes the
arc within `1` of `π` and moves `0`.  This twist preserves the circle of second angle zero, is the
identity on the coordinate at the puncture, and carries the circle of first angle zero to a circle
that crosses both coordinate circles once.

## Main definitions

* `FloerTheory.AbsoluteGrading.puncturedTwist`: the twist.
* `FloerTheory.AbsoluteGrading.twistCircle`: the image of the circle of first angle zero.

## Main results

* `FloerTheory.AbsoluteGrading.puncturedTwist_eq_self`: it fixes the coordinate at the puncture.
* `FloerTheory.AbsoluteGrading.isHandleTriple_twist`: the coordinate circles and the new circle.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Real ComplexConjugate Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The angles of a point of the torus, in `(-π, π]`. -/
def torusAngles (q : AngleTorus) : ℂ :=
  ((q.1 : ℂ).arg : ℂ) + ((q.2 : ℂ).arg : ℂ) * Complex.I

/-- They project to the point. -/
theorem proj_torusAngles (q : AngleTorus) : AngleTorus.proj (torusAngles q) = q := by
  rw [torusAngles, AngleTorus.proj_ofReal_add, Circle.exp_arg, Circle.exp_arg]
  rfl

/-- The map of the torus of a map of the plane. -/
def descendTorus (L : ℂ → ℂ) (q : AngleTorus) : AngleTorus :=
  AngleTorus.proj (L (torusAngles q))

/-- The map of the torus lifts to the map of the plane, if this respects the projection. -/
theorem descendTorus_proj {L : ℂ → ℂ} (hL : ∀ z z', AngleTorus.proj z = AngleTorus.proj z' →
    AngleTorus.proj (L z) = AngleTorus.proj (L z')) (z : ℂ) :
    descendTorus L (AngleTorus.proj z) = AngleTorus.proj (L z) :=
  hL _ _ (proj_torusAngles _)

/-- The map of the torus is smooth with the map of the plane. -/
theorem contMDiff_descendTorus {L : ℂ → ℂ} (hd : ContDiff ℝ ∞ L)
    (hL : ∀ z z', AngleTorus.proj z = AngleTorus.proj z' →
      AngleTorus.proj (L z) = AngleTorus.proj (L z')) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (descendTorus L) := fun q => by
  have := SmoothEmbedding.isManifold_real AngleTorus
  have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun q' : AngleTorus => L (chartAt ℂ q q' + torusAngles q)) q := by
    have he : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q) q := by
      simpa using contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := q)
    exact (hd.comp (contDiff_id.add contDiff_const)).contMDiff.contMDiffAt.comp q he
  refine ((hasMFDerivAt_proj _).1.comp q hm).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with q' hq'
  have h : AngleTorus.proj (chartAt ℂ q q' + torusAngles q) = q' :=
    (AngleTorus.chart_symm_eq_proj q _).symm.trans ((chartAt ℂ q).left_inv hq')
  show descendTorus L q' = AngleTorus.proj (L (chartAt ℂ q q' + torusAngles q))
  conv_lhs => rw [← h, descendTorus_proj hL]

/-- The shift of an angle: the identity where the cosine is at most `-1 / 2`. -/
def turnShift (x : ℝ) : ℝ :=
  x + expNegInvGlue (Real.cos x + 1 / 2) / 4

/-- The angle added by the twist: it rises by a whole turn within `π / 2` of every whole turn. -/
def turnRise (y : ℝ) : ℝ :=
  2 * π * Real.periodicStep 0 (2 * (1 / 4)) id (y / (2 * π))

/-- The shift is smooth. -/
theorem contDiff_turnShift : ContDiff ℝ ∞ turnShift :=
  contDiff_id.add ((expNegInvGlue.contDiff.comp
    (Real.contDiff_cos.add contDiff_const)).div_const _)

/-- The rise is smooth. -/
theorem contDiff_turnRise : ContDiff ℝ ∞ turnRise :=
  contDiff_const.mul ((NegativeDefinite.contDiff_periodicStep_id (by norm_num) (by norm_num)).comp
    (contDiff_id.div_const _))

/-- The shift commutes with whole turns. -/
theorem turnShift_add_turns (x : ℝ) (m : ℤ) :
    turnShift (x + m * (2 * π)) = turnShift x + m * (2 * π) := by
  simp only [turnShift, Real.cos_add_int_mul_two_pi]
  ring

/-- The slope of the shift is positive. -/
theorem exists_hasDerivAt_turnShift (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt turnShift d x := by
  set s := Real.cos x + 1 / 2
  have hg : HasDerivAt expNegInvGlue (s⁻¹ ^ 2 * expNegInvGlue s) s := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s
  have h0 : 0 ≤ s⁻¹ ^ 2 * expNegInvGlue s :=
    mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have h2 : s⁻¹ ^ 2 * expNegInvGlue s ≤ 2 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [expNegInvGlue.zero_of_nonpos hs, mul_zero]
      norm_num
    · have ht : 0 < s⁻¹ := inv_pos.2 hs
      rw [expNegInvGlue, if_neg (not_le.2 hs), Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.quadratic_le_exp_of_nonneg ht.le]
  have hc : HasDerivAt (fun z => expNegInvGlue (Real.cos z + 1 / 2))
      (s⁻¹ ^ 2 * expNegInvGlue s * -Real.sin x) x :=
    hg.comp_of_eq x ((Real.hasDerivAt_cos x).add_const (1 / 2)) rfl
  refine ⟨1 + s⁻¹ ^ 2 * expNegInvGlue s * -Real.sin x / 4, ?_,
    (hasDerivAt_id' x).add (hc.div_const 4)⟩
  nlinarith [Real.sin_le_one x, Real.neg_one_le_sin x]

/-- The shift increases. -/
theorem strictMono_turnShift : StrictMono turnShift :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, hx⟩ := exists_hasDerivAt_turnShift x
    rwa [hx.deriv]

/-- The shift moves every angle by at most `1 / 4`. -/
theorem turnShift_mem (x : ℝ) : turnShift x ∈ Icc x (x + 1 / 4) := by
  have h1 : expNegInvGlue (Real.cos x + 1 / 2) ≤ 1 := by
    rw [expNegInvGlue]
    split_ifs with h
    exacts [zero_le_one, Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))]
  exact ⟨le_add_of_nonneg_right (div_nonneg (expNegInvGlue.nonneg _) (by norm_num)),
    add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by norm_num))⟩

/-- Every angle is a shifted one. -/
theorem surjective_turnShift : Surjective turnShift := fun y => by
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show y - 1 / 4 ≤ y by linarith)
    contDiff_turnShift.continuous.continuousOn
    (show y ∈ Icc (turnShift (y - 1 / 4)) (turnShift y) from
      ⟨by linarith [(turnShift_mem (y - 1 / 4)).2], (turnShift_mem y).1⟩)
  exact ⟨x, hx⟩

/-- The shift as an increasing bijection of the line. -/
def turnShiftIso : ℝ ≃o ℝ :=
  strictMono_turnShift.orderIsoOfSurjective turnShift surjective_turnShift

/-- Its inverse is smooth. -/
theorem contDiff_turnShiftIso_symm : ContDiff ℝ ∞ turnShiftIso.symm := by
  choose d hd hx using exists_hasDerivAt_turnShift
  exact Homeomorph.contDiff_symm_deriv turnShiftIso.toHomeomorph (fun x => (hd x).ne') hx
    contDiff_turnShift

/-- The shift keeps the angles within one of `π`. -/
theorem turnShift_eq_self {x : ℝ} (hx : |x - π| < 1) : turnShift x = x := by
  have h : 1 / 2 < Real.cos (x - π) := by
    have := Real.one_sub_sq_div_two_le_cos (x := x - π)
    nlinarith [sq_abs (x - π), abs_nonneg (x - π)]
  rw [Real.cos_sub_pi] at h
  rw [turnShift, expNegInvGlue.zero_of_nonpos (by linarith), zero_div, add_zero]

/-- Angles of one point are shifted to angles of one point. -/
theorem exp_turnShift_congr {x x' : ℝ} (h : Circle.exp x = Circle.exp x') :
    Circle.exp (turnShift x) = Circle.exp (turnShift x') := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  exact Circle.exp_eq_exp.2 ⟨m, turnShift_add_turns x' m⟩

/-- Angles of one point are shifted back to angles of one point. -/
theorem exp_turnShiftIso_symm_congr {x x' : ℝ} (h : Circle.exp x = Circle.exp x') :
    Circle.exp (turnShiftIso.symm x) = Circle.exp (turnShiftIso.symm x') := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  refine Circle.exp_eq_exp.2 ⟨m, turnShiftIso.injective ?_⟩
  rw [OrderIso.apply_symm_apply]
  exact ((turnShift_add_turns _ m).trans
    (congrArg (· + (m : ℝ) * (2 * π)) (turnShiftIso.apply_symm_apply x'))).symm

/-- Angles of one point add one angle. -/
theorem exp_turnRise_congr {y y' : ℝ} (h : Circle.exp y = Circle.exp y') :
    Circle.exp (turnRise y) = Circle.exp (turnRise y') := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
  rw [turnRise, turnRise, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne',
    Real.periodicStep_add_int]
  ring

/-- The angle added is a whole turn within one of `π`. -/
theorem turnRise_eq {y : ℝ} (hy : |y - π| < 1) : turnRise y = 2 * π := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have hπ := Real.pi_gt_three
  have h3 : (1 / 4 : ℝ) ≤ y / (2 * π) := by rw [le_div_iff₀ Real.two_pi_pos]; linarith
  have h4 : y / (2 * π) ≤ 3 / 4 := by rw [div_le_iff₀ Real.two_pi_pos]; linarith
  rw [turnRise, NegativeDefinite.periodicStep_id_eq (by norm_num) (by norm_num) 0
    (by rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith)]; linarith), Int.cast_zero, zero_add,
    sub_zero, Real.smoothStep_of_ge (by norm_num) h3, mul_one]

/-- Half a turn is added at zero. -/
theorem turnRise_zero : turnRise 0 = π := by
  rw [turnRise, zero_div, NegativeDefinite.periodicStep_id_eq (by norm_num) (by norm_num) 0
    (by norm_num), Int.cast_zero, zero_add, sub_zero, Real.smoothStep, Real.smoothTransition]
  norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

/-- The twist on the plane. -/
def twistPlane (z : ℂ) : ℂ :=
  (turnShift (z.re + turnRise z.im) : ℂ) + (z.im : ℂ) * Complex.I

/-- Its inverse. -/
def untwistPlane (z : ℂ) : ℂ :=
  ((turnShiftIso.symm z.re - turnRise z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

/-- Both are smooth. -/
theorem contDiff_twistPlane : ContDiff ℝ ∞ twistPlane ∧ ContDiff ℝ ∞ untwistPlane := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hI : ContDiff ℝ ∞ fun z : ℂ => (z.im : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp him).mul contDiff_const
  exact ⟨(Complex.ofRealCLM.contDiff.comp
      (contDiff_turnShift.comp (hre.add (contDiff_turnRise.comp him)))).add hI,
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_turnShiftIso_symm.comp hre).sub (contDiff_turnRise.comp him))).add hI⟩

/-- Both respect the projection. -/
theorem proj_twistPlane_congr {z z' : ℂ} (h : AngleTorus.proj z = AngleTorus.proj z') :
    AngleTorus.proj (twistPlane z) = AngleTorus.proj (twistPlane z') ∧
      AngleTorus.proj (untwistPlane z) = AngleTorus.proj (untwistPlane z') := by
  have h1 : Circle.exp z.re = Circle.exp z'.re := congrArg Prod.fst h
  have h2 : Circle.exp z.im = Circle.exp z'.im := congrArg Prod.snd h
  simp only [twistPlane, untwistPlane, AngleTorus.proj_ofReal_add]
  rw [h2, exp_turnShift_congr (x' := z'.re + turnRise z'.im) (by
    rw [Circle.exp_add, Circle.exp_add, h1, exp_turnRise_congr h2]), Circle.exp_sub,
    Circle.exp_sub, exp_turnShiftIso_symm_congr h1, exp_turnRise_congr h2]
  exact ⟨rfl, rfl⟩

/-- They are inverse to each other. -/
theorem untwistPlane_twistPlane (z : ℂ) :
    untwistPlane (twistPlane z) = z ∧ twistPlane (untwistPlane z) = z := by
  constructor <;> refine Complex.ext ?_ (by simp [twistPlane, untwistPlane])
  · show (untwistPlane (twistPlane z)).re = z.re
    have : turnShiftIso.symm (turnShift (z.re + turnRise z.im)) = z.re + turnRise z.im :=
      turnShiftIso.symm_apply_apply _
    simp [twistPlane, untwistPlane, this]
  · show (twistPlane (untwistPlane z)).re = z.re
    have : turnShift (turnShiftIso.symm z.re) = z.re := turnShiftIso.apply_symm_apply _
    simp [twistPlane, untwistPlane, this]

/-- **The twist of the torus.** -/
def puncturedTwist : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := descendTorus twistPlane
  invFun := descendTorus untwistPlane
  left_inv q := by
    show descendTorus untwistPlane (AngleTorus.proj _) = q
    rw [descendTorus_proj fun _ _ h => (proj_twistPlane_congr h).2, (untwistPlane_twistPlane _).1,
      proj_torusAngles]
  right_inv q := by
    show descendTorus twistPlane (AngleTorus.proj _) = q
    rw [descendTorus_proj fun _ _ h => (proj_twistPlane_congr h).1, (untwistPlane_twistPlane _).2,
      proj_torusAngles]
  contMDiff_toFun :=
    contMDiff_descendTorus contDiff_twistPlane.1 fun _ _ h => (proj_twistPlane_congr h).1
  contMDiff_invFun :=
    contMDiff_descendTorus contDiff_twistPlane.2 fun _ _ h => (proj_twistPlane_congr h).2

/-- The twist in angles. -/
theorem puncturedTwist_proj (z : ℂ) :
    puncturedTwist (AngleTorus.proj z) = AngleTorus.proj (twistPlane z) :=
  descendTorus_proj (fun _ _ h => (proj_twistPlane_congr h).1) z

/-- The twist keeps the second angle. -/
theorem puncturedTwist_snd (q : AngleTorus) : (puncturedTwist q).2 = q.2 := by
  show Circle.exp (twistPlane (torusAngles q)).im = q.2
  simp [twistPlane, torusAngles, Circle.exp_arg]

/-- The twist fixes the coordinate at the puncture. -/
theorem puncturedTwist_eq_self {q : AngleTorus} (hq : q ∈ (torusCoordinates.coord 0).source) :
    puncturedTwist q = q := by
  obtain ⟨hs, hn⟩ := (mem_scaledChart_source _ 0 _ _).1 hq
  rw [sub_zero, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hn
  set w := chartAt ℂ torusCenter q with hw
  have hq' : AngleTorus.proj (w + ((π : ℂ) + (π : ℂ) * Complex.I)) = q := by
    refine Eq.trans ?_ ((chartAt ℂ torusCenter).left_inv hs)
    refine Eq.trans ?_ (AngleTorus.chart_symm_eq_proj torusCenter w).symm
    simp [torusCenter, AngleTorus.mk]
  set z := w + ((π : ℂ) + (π : ℂ) * Complex.I) with hz
  have hre : |z.re - π| < 1 := by
    rw [show z.re - π = w.re by simp [hz]]
    exact (Complex.abs_re_le_norm w).trans_lt (by linarith)
  have him : |z.im - π| < 1 := by
    rw [show z.im - π = w.im by simp [hz]]
    exact (Complex.abs_im_le_norm w).trans_lt (by linarith)
  rw [← hq', puncturedTwist_proj, twistPlane, AngleTorus.proj_ofReal_add]
  refine congrArg (AngleTorus.mk · (Circle.exp z.im)) ?_
  refine (exp_turnShift_congr ?_).trans (congrArg Circle.exp (turnShift_eq_self hre))
  rw [turnRise_eq him, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- A point off the coordinate at the puncture stays off it. -/
theorem puncturedTwist_notMem {q : AngleTorus} (hq : q ∉ (torusCoordinates.coord 0).source) :
    puncturedTwist q ∉ (torusCoordinates.coord 0).source := fun h =>
  hq (puncturedTwist.injective (puncturedTwist_eq_self h) ▸ h)

/-- The twist preserves the circle of second angle zero. -/
theorem image_puncturedTwist_lower : puncturedTwist '' range torusLower = range torusLower := by
  have hl : ∀ q : AngleTorus, q ∈ range torusLower ↔ q.2 = 1 := fun q =>
    ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hl _).2 ((puncturedTwist_snd p).trans ((hl p).1 hp))
  · intro hq
    refine ⟨puncturedTwist.symm q, (hl _).2 ?_, puncturedTwist.apply_symm_apply q⟩
    rw [← puncturedTwist_snd, puncturedTwist.apply_symm_apply]
    exact (hl q).1 hq

/-- The image of the circle of first angle zero. -/
def twistCircle (t : Circle) : AngleTorus :=
  puncturedTwist (torusUpper t)

/-- The new circle in angles. -/
theorem twistCircle_exp (y : ℝ) : twistCircle (Circle.exp y) =
    AngleTorus.proj ((turnShift (turnRise y) : ℂ) + (y : ℂ) * Complex.I) := by
  have h : torusUpper (Circle.exp y) = AngleTorus.proj ((y : ℂ) * Complex.I) := by
    simp [torusUpper, AngleTorus.proj]
  rw [twistCircle, h, puncturedTwist_proj]
  simp [twistPlane]

/-- The first angle of the new circle. -/
theorem twistCircle_fst (t : Circle) :
    (twistCircle t).1 = Circle.exp (turnShift (turnRise (t : ℂ).arg)) := by
  conv_lhs => rw [← Circle.exp_arg t, twistCircle_exp, AngleTorus.proj_ofReal_add]
  rfl

/-- The level of the step at a crossing with the circle of first angle zero. -/
def crossLevel : ℝ := turnShiftIso.symm 0 / (2 * π) + 1

/-- This level is between zero and one. -/
theorem crossLevel_mem : crossLevel ∈ Ioo (0 : ℝ) 1 := by
  have h0 : turnShift (turnShiftIso.symm 0) = 0 := turnShiftIso.apply_symm_apply 0
  have h1 : turnShiftIso.symm 0 < 0 := by
    have hp : 0 < turnShift 0 := by
      rw [turnShift, zero_add, Real.cos_zero]
      exact div_pos (expNegInvGlue.pos_of_pos (by norm_num)) (by norm_num)
    exact strictMono_turnShift.lt_iff_lt.1 (h0.trans_lt hp)
  have h2 := (turnShift_mem (turnShiftIso.symm 0)).2
  rw [h0] at h2
  have h3 : -1 < turnShiftIso.symm 0 / (2 * π) := by
    rw [lt_div_iff₀ Real.two_pi_pos]
    linarith [Real.pi_gt_three]
  exact ⟨by rw [crossLevel]; linarith,
    by rw [crossLevel]; linarith [div_neg_of_neg_of_pos h1 Real.two_pi_pos]⟩

/-- At a crossing the step is on its rise, at that level. -/
theorem exists_of_exp_turnShift_turnRise {y : ℝ}
    (h : Circle.exp (turnShift (turnRise y)) = 1) :
    ∃ m : ℤ, m = round (y / (2 * π)) ∧ y / (2 * π) - m ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∧
      Real.smoothStep (-(1 / 4)) (1 / 4) (y / (2 * π) - m) = crossLevel := by
  set u := y / (2 * π) with hu
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have hr : turnRise y = turnShiftIso.symm 0 + n * (2 * π) := strictMono_turnShift.injective (by
    rw [hn, turnShift_add_turns, show turnShift (turnShiftIso.symm 0) = 0 from
      turnShiftIso.apply_symm_apply 0, zero_add])
  have hlev : turnShiftIso.symm 0 = 2 * π * (crossLevel - 1) := by
    rw [crossLevel, add_sub_cancel_right, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  set s := Real.smoothStep (-(1 / 4)) (1 / 4) (u - round u) with hs
  have hval : Real.periodicStep 0 (2 * (1 / 4)) id u = round u + s :=
    (NegativeDefinite.periodicStep_id_eventuallyEq (by norm_num) (by norm_num) u).self_of_nhds
  rw [turnRise, ← hu, hval, hlev] at hr
  have he : s - crossLevel = ((n - round u - 1 : ℤ) : ℝ) :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination hr)
  have hlev' := crossLevel_mem
  have hz : n - round u - 1 = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n - round u - 1 : ℤ) : ℝ)| < 1 := by
      have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
      rw [← he, abs_lt]
      constructor <;> linarith [hlev'.1, hlev'.2]
    exact_mod_cast this)
  rw [hz, Int.cast_zero, sub_eq_zero] at he
  refine ⟨_, rfl, ⟨?_, ?_⟩, he⟩ <;> by_contra hle <;> rw [not_lt] at hle
  · rw [hs, Real.smoothStep_of_le (by norm_num) hle] at he
    linarith [hlev'.1]
  · rw [hs, Real.smoothStep_of_ge (by norm_num) hle] at he
    linarith [hlev'.2]

/-- The velocity of the new circle: transversal to both coordinate circles at their crossings. -/
theorem velocity_twistCircle (t : Circle) :
    ∃ a : ℝ, velocity twistCircle t = a + Complex.I ∧ ((twistCircle t).1 = 1 → a ≠ 0) := by
  set y := (t : ℂ).arg
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_turnShift (turnRise y)
  have hR : HasDerivAt turnRise (deriv turnRise y) y :=
    (contDiff_turnRise.differentiable (by simp) y).hasDerivAt
  refine ⟨d * deriv turnRise y, ?_, fun h => mul_ne_zero hd0.ne' ?_⟩
  · have hF : HasDerivAt (fun θ : ℝ => ((turnShift (turnRise (y + θ)) : ℝ) : ℂ) +
        ((y + θ : ℝ) : ℂ) * Complex.I) (((d * deriv turnRise y : ℝ) : ℂ) + 1 * Complex.I) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => y + θ) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add y
      have h2 : HasDerivAt (fun θ : ℝ => turnShift (turnRise (y + θ)))
          (d * deriv turnRise y) 0 := by
        have := (hd.comp y hR).comp_of_eq 0 h1 (add_zero y).symm
        rwa [mul_one] at this
      exact h2.ofReal_comp.add ((HasDerivAt.ofReal_comp h1).mul_const Complex.I)
    rw [velocity, AngleTorus.deriv_chartAt_of_eq_proj (fun θ => by
      rw [← twistCircle_exp, Circle.exp_add, Circle.exp_arg]) hF, one_mul]
  · rw [twistCircle_fst] at h
    obtain ⟨m, rfl, hu, -⟩ := exists_of_exp_turnShift_turnRise h
    set u := y / (2 * π)
    have h1 : HasDerivAt (Real.periodicStep 0 (2 * (1 / 4)) id)
        (deriv (Real.smoothStep (-(1 / 4)) (1 / 4)) (u - round u)) u := by
      refine HasDerivAt.congr_of_eventuallyEq ?_
        (NegativeDefinite.periodicStep_id_eventuallyEq (by norm_num) (by norm_num) u)
      have := ((((Real.contDiff_smoothStep (-(1 / 4)) (1 / 4)).differentiable
        (by simp) _).hasDerivAt).comp u
          ((hasDerivAt_id' u).sub_const (round u : ℝ))).const_add (round u : ℝ)
      simpa using this
    have h2 : HasDerivAt turnRise _ y :=
      ((h1.comp y ((hasDerivAt_id' y).div_const (2 * π))).const_mul (2 * π))
    rw [h2.deriv]
    exact mul_ne_zero Real.two_pi_pos.ne' (mul_ne_zero
      (Real.deriv_smoothStep_pos hu.1 hu.2).ne' (one_div_ne_zero Real.two_pi_pos.ne'))

/-- The new circle meets the circle of first angle zero in one point. -/
theorem exists_range_torusUpper_inter_twistCircle :
    ∃ p, range torusUpper ∩ range twistCircle = {p} := by
  obtain ⟨u, hu, hlev⟩ := intermediate_value_Icc (show (-(1 / 4) : ℝ) ≤ 1 / 4 by norm_num)
    (Real.contDiff_smoothStep _ _).continuous.continuousOn
    (show crossLevel ∈ Icc (Real.smoothStep (-(1 / 4)) (1 / 4) (-(1 / 4)))
        (Real.smoothStep (-(1 / 4)) (1 / 4) (1 / 4)) by
      rw [Real.smoothStep_of_le (by norm_num) le_rfl, Real.smoothStep_of_ge (by norm_num) le_rfl]
      exact Ioo_subset_Icc_self crossLevel_mem)
  have hfst : (twistCircle (Circle.exp (2 * π * u))).1 = 1 := by
    rw [twistCircle_exp, AngleTorus.proj_ofReal_add]
    show Circle.exp (turnShift (turnRise (2 * π * u))) = 1
    rw [turnRise, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      NegativeDefinite.periodicStep_id_eq (by norm_num) (by norm_num) 0
        (by rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith [hu.1, hu.2]),
      Int.cast_zero, zero_add, sub_zero, hlev, crossLevel, mul_add,
      mul_div_cancel₀ _ Real.two_pi_pos.ne',
      show (2 * π * 1 : ℝ) = ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, turnShift_add_turns,
      show turnShift (turnShiftIso.symm 0) = 0 from turnShiftIso.apply_symm_apply 0, zero_add]
    exact Circle.exp_eq_one.2 ⟨1, rfl⟩
  refine ⟨twistCircle (Circle.exp (2 * π * u)),
    Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, _, rfl⟩)⟩
  · rintro p ⟨⟨s, hs⟩, t, rfl⟩
    have ht : (twistCircle t).1 = 1 := (congrArg Prod.fst hs).symm
    rw [twistCircle_fst] at ht
    obtain ⟨m, -, hm, hm'⟩ := exists_of_exp_turnShift_turnRise ht
    have hmu : (t : ℂ).arg / (2 * π) - m = u :=
      Real.strictMonoOn_smoothStep.injOn (Ioo_subset_Icc_self hm) hu (hm'.trans hlev.symm)
    refine congrArg twistCircle ((Circle.exp_arg t).symm.trans (Circle.exp_eq_exp.2 ⟨m, ?_⟩))
    rw [← hmu]
    field_simp
    ring
  · exact ⟨(twistCircle (Circle.exp (2 * π * u))).2, Prod.ext hfst.symm rfl⟩

/-- **The coordinate circles and the new circle** are three circles of a handle. -/
theorem isHandleTriple_twist : IsHandleTriple ![torusLower, torusUpper, twistCircle] := by
  have v0 : ∀ s, velocity torusLower s = 1 := fun s => AngleTorus.deriv_chartAt_fst 1 s
  have v1 : ∀ s, velocity torusUpper s = Complex.I := fun s => AngleTorus.deriv_chartAt_snd 1 s
  have hr : range twistCircle = puncturedTwist '' range torusUpper := range_comp _ _
  have m01 : range torusLower ∩ range torusUpper = {AngleTorus.mk 1 1} :=
    range_torusLower_inter_range_torusUpper
  have m02 : range torusLower ∩ range twistCircle = {AngleTorus.mk (Circle.exp π) 1} := by
    conv_lhs => rw [hr, ← image_puncturedTwist_lower]
    rw [← image_inter (f := ⇑puncturedTwist) puncturedTwist.injective, m01, image_singleton]
    refine congrArg _ ((congrArg twistCircle Circle.exp_zero.symm).trans ?_)
    rw [twistCircle_exp, turnRise_zero, turnShift_eq_self (by simp), AngleTorus.proj_ofReal_add,
      Circle.exp_zero]
  obtain ⟨p, m12⟩ := exists_range_torusUpper_inter_twistCircle
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_,
    fun i j hij => ?_, ?_⟩
  · fin_cases i
    exacts [AngleTorus.contMDiff_fst 1, AngleTorus.contMDiff_snd 1,
      AngleTorus.contMDiff_of_eq_proj twistCircle_exp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_turnShift.comp contDiff_turnRise)).add
          (Complex.ofRealCLM.contDiff.mul contDiff_const))]
  · fin_cases i
    exacts [fun _ _ h => congrArg Prod.fst h, fun _ _ h => congrArg Prod.snd h,
      fun _ _ h => congrArg Prod.snd (puncturedTwist.injective h)]
  · fin_cases i
    · exact fun s => (v0 s).trans_ne one_ne_zero
    · exact fun s => (v1 s).trans_ne Complex.I_ne_zero
    · intro s h
      obtain ⟨a, ha, -⟩ := velocity_twistCircle s
      simpa using congrArg Complex.im (ha.symm.trans h)
  · fin_cases i
    exacts [fun t => (mk_notMem_torusCoord_source t).1, fun t => (mk_notMem_torusCoord_source t).2,
      fun t => puncturedTwist_notMem (mk_notMem_torusCoord_source t).2]
  · fin_cases i
    · exact isPreconnected_compl_torusLower.1
    · exact isPreconnected_compl_torusLower.2
    · show IsPreconnected (range twistCircle)ᶜ
      rw [hr, ← image_compl_eq (f := ⇑puncturedTwist) puncturedTwist.bijective]
      exact isPreconnected_compl_torusLower.2.image _ puncturedTwist.continuous.continuousOn
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ⟨_, m01⟩, ⟨_, m02⟩, ⟨_, (inter_comm _ _).trans m01⟩, absurd rfl hij,
      ⟨_, m12⟩, ⟨_, (inter_comm _ _).trans m02⟩, ⟨_, (inter_comm _ _).trans m12⟩, absurd rfl hij]
  · intro s t he
    obtain ⟨a, ha, ha'⟩ := velocity_twistCircle t
    obtain ⟨b, hb, hb'⟩ := velocity_twistCircle s
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | simp [v0, v1, ha, hb, Complex.mul_im]
    · exact ha' (congrArg Prod.fst he).symm
    · exact hb' (congrArg Prod.fst he)
  · refine eq_empty_of_forall_notMem fun q hq => ?_
    have h1 : q = AngleTorus.mk 1 1 := m01.subset hq.1
    have h2 : q = AngleTorus.mk (Circle.exp π) 1 := m02.subset ⟨hq.1.1, hq.2⟩
    have h3 := congrArg (fun u : Circle => (u : ℂ).re) (congrArg Prod.fst (h1.symm.trans h2))
    simp only [AngleTorus.mk, Circle.coe_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.one_re, Real.cos_pi] at h3
    norm_num at h3

end FloerTheory.AbsoluteGrading

end
