/-
A twist of the torus along a coordinate line, supported in a band.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.FurtherTheory.SMoveTorus.Square
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.HyperplaneSides
import Canon.Surface.PlanarModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The twist in a band of the torus

The band `|y - 1/2| ≤ δ` is the image of the annulus `1 ≤ |z| ≤ 2` by an orientation preserving
map: the radius gives the height and the angle gives the other coordinate, backwards.  The turn
of the annulus read in the band is the shear `x ↦ x + f(y)` with `f` rising from `0` to `1`,
which is homotopic to the shear `(x, y) ↦ (x + y, y)`.

## Main definitions

* `BordismPresentation.ModularFunctor.bandAnnulus δ`: the map of the annulus.
* `BordismPresentation.ModularFunctor.bandShear δ`: the twist.

## Main results

* `BordismPresentation.ModularFunctor.bandShear_bandAnnulus`, `bandShear_of_notMem`.
* `BordismPresentation.ModularFunctor.preservesOrientationAt_bandAnnulus`.
* `BordismPresentation.ModularFunctor.homotopic_bandShear`.
-/

open Set Metric Manifold.FlatTorus
open scoped Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the torus with two given coordinates. -/
def coordPoint (a b : AddCircle (1 : ℝ)) : Manifold.FlatTorus 2 :=
  fun i => if i = 0 then a else b

theorem coordPoint_zero (a b : AddCircle (1 : ℝ)) : coordPoint a b 0 = a :=
  rfl

theorem coordPoint_one (a b : AddCircle (1 : ℝ)) : coordPoint a b 1 = b :=
  rfl

theorem coordPoint_eta (q : Manifold.FlatTorus 2) : coordPoint (q 0) (q 1) = q := by
  funext i
  fin_cases i <;> rfl

theorem continuous_coordPoint {X : Type*} [TopologicalSpace X] {a b : X → AddCircle (1 : ℝ)}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => coordPoint (a x) (b x) :=
  continuous_pi fun i => by
    fin_cases i
    exacts [ha, hb]

/-- The profile rising from `0` to `1` over the band. -/
def bandStep (δ s : ℝ) : ℝ :=
  max 0 (min 1 ((s - (1 / 2 - δ)) / (2 * δ)))

/-- The difference of the profile and the identity, a function on the circle. -/
def stepGap (δ : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIco 1 0 fun s => bandStep δ s - s

variable {δ : ℝ}

theorem continuous_bandStep : Continuous (bandStep δ) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

theorem bandStep_of_le (hδ : 0 < δ) {s : ℝ} (h : s ≤ 1 / 2 - δ) : bandStep δ s = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

theorem bandStep_of_ge (hδ : 0 < δ) {s : ℝ} (h : 1 / 2 + δ ≤ s) : bandStep δ s = 1 := by
  rw [bandStep, min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith)), max_eq_right one_pos.le]

theorem continuous_stepGap (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : Continuous (stepGap δ) :=
  AddCircle.liftIco_continuous
    (by rw [bandStep_of_le hδ (by linarith), bandStep_of_ge hδ (by linarith)]; norm_num)
    (continuous_bandStep.sub continuous_id).continuousOn

theorem stepGap_coe {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    stepGap δ (s : AddCircle (1 : ℝ)) = bandStep δ s - s :=
  AddCircle.liftIco_zero_coe_apply hs

/-- The twist of the band. -/
def bandShear (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 where
  toFun q := coordPoint (q 0 + (q 1 + (stepGap δ (q 1) : AddCircle (1 : ℝ)))) (q 1)
  invFun q := coordPoint (q 0 - (q 1 + (stepGap δ (q 1) : AddCircle (1 : ℝ)))) (q 1)
  left_inv q := by
    simp only [coordPoint_zero, coordPoint_one, add_sub_cancel_right, coordPoint_eta]
  right_inv q := by
    simp only [coordPoint_zero, coordPoint_one, sub_add_cancel, coordPoint_eta]
  continuous_toFun := continuous_coordPoint ((continuous_apply 0).add ((continuous_apply 1).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_stepGap hδ hδ').comp (continuous_apply 1))))) (continuous_apply 1)
  continuous_invFun := continuous_coordPoint ((continuous_apply 0).sub ((continuous_apply 1).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_stepGap hδ hδ').comp (continuous_apply 1))))) (continuous_apply 1)

/-- The twist of the band is homotopic to the shear `(x, y) ↦ (x + y, y)`. -/
theorem homotopic_bandShear (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    (matrixContinuousMap dehnTwistMatrix.1).Homotopic
      (bandShear hδ hδ' : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) := by
  refine ⟨{ toFun := fun p => coordPoint
              (p.2 0 + (p.2 1 + (((p.1 : ℝ) * stepGap δ (p.2 1) : ℝ) : AddCircle (1 : ℝ))))
              (p.2 1)
            continuous_toFun := ?_
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_ }⟩
  · exact continuous_coordPoint (((continuous_apply 0).comp continuous_snd).add
      (((continuous_apply 1).comp continuous_snd).add ((AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_subtype_val.comp continuous_fst).mul ((continuous_stepGap hδ hδ').comp
          ((continuous_apply 1).comp continuous_snd))))))
      ((continuous_apply 1).comp continuous_snd)
  · funext i
    show _ = ∑ j, (dehnTwistMatrix.1 i j) • q j
    fin_cases i <;>
      simp [Fin.sum_univ_two, dehnTwistMatrix, coordPoint]
  · show coordPoint _ _ = coordPoint _ _
    simp

/-- Minus the angle of a number, in turns. -/
def backTurns (z : ℂ) : AddCircle (1 : ℝ) :=
  ((-(Complex.arg z / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ))

theorem coe_eq_coe_of_angle {a b : ℝ} (h : (a : Real.Angle) = b) :
    ((-(a / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) = ((-(b / (2 * Real.pi)) : ℝ)) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-k, ?_⟩
  rw [zsmul_eq_mul, mul_one, Int.cast_neg]
  field_simp
  linarith

/-- Minus the angle of a product. -/
theorem backTurns_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    backTurns (z * w) = backTurns z + backTurns w := by
  rw [backTurns, backTurns, backTurns, ← AddCircle.coe_add]
  have h : ((Complex.arg (z * w) : ℝ) : Real.Angle) =
      ((Complex.arg z + Complex.arg w : ℝ) : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hz hw, Real.Angle.coe_add]
  rw [coe_eq_coe_of_angle h]
  congr 1
  ring

/-- Minus the angle of `exp (iθ)`. -/
theorem backTurns_exp (θ : ℝ) :
    backTurns (Complex.exp (θ * Complex.I)) = ((-(θ / (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) := by
  refine coe_eq_coe_of_angle ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h := Complex.arg_cos_add_sin_mul_I_coe_angle (θ : Real.Angle)
  simpa using h

theorem continuousAt_backTurns {z : ℂ} (hz : z ≠ 0) : ContinuousAt backTurns z := by
  have h := ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne'
      one_ne_zero).continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)).neg
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  show -(AddCircle.homeomorphAddCircle _ _ _ _ ((Complex.arg w : ℝ) : AddCircle (2 * Real.pi))) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk, backTurns, ← AddCircle.coe_neg, mul_one,
    ← div_eq_mul_inv]

/-- The map of the annulus onto the band. -/
def bandAnnulus (δ : ℝ) (z : ℂ) : Manifold.FlatTorus 2 :=
  coordPoint (backTurns z) ((1 / 2 + δ * (2 * ‖z‖ - 3) : ℝ) : AddCircle (1 : ℝ))

theorem ne_zero_of_mem_annulus {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1) : z ≠ 0 :=
  fun h => hz.2 (by simp [h])

theorem norm_mem_of_mem_annulus {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1) :
    ‖z‖ ∈ Icc (1 : ℝ) 2 :=
  ⟨not_lt.1 fun h => hz.2 (by simpa using h), by simpa using hz.1⟩

theorem continuousAt_bandAnnulus {z : ℂ} (hz : z ≠ 0) : ContinuousAt (bandAnnulus δ) z :=
  continuousAt_pi.2 fun i => by
    fin_cases i
    · exact continuousAt_backTurns hz
    · exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_const.add (continuous_const.mul
          ((continuous_const.mul continuous_norm).sub continuous_const)))).continuousAt

theorem continuousOn_bandAnnulus :
    ContinuousOn (bandAnnulus δ) (closedBall (0 : ℂ) 2 \ ball 0 1) := fun _ hz =>
  (continuousAt_bandAnnulus (ne_zero_of_mem_annulus hz)).continuousWithinAt

/-- The height in the band. -/
theorem height_mem_of_mem_annulus (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1) :
    1 / 2 + δ * (2 * ‖z‖ - 3) ∈ Icc (1 / 2 - δ) (1 / 2 + δ) := by
  obtain ⟨h1, h2⟩ := norm_mem_of_mem_annulus hz
  constructor <;> nlinarith

theorem injOn_bandAnnulus (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    InjOn (bandAnnulus δ) (closedBall (0 : ℂ) 2 \ ball 0 1) := by
  intro z hz w hw h
  have hn := height_mem_of_mem_annulus hδ hz
  have hn' := height_mem_of_mem_annulus hδ hw
  have h1 : ‖z‖ = ‖w‖ := by
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show _ ∈ Ico (0 : ℝ) (0 + 1) from ⟨by linarith [hn.1], by linarith [hn.2]⟩)
      (show _ ∈ Ico (0 : ℝ) (0 + 1) from ⟨by linarith [hn'.1], by linarith [hn'.2]⟩)).1
      (congrFun h 1)
    have e' := mul_left_cancel₀ hδ.ne' (add_left_cancel e)
    linarith
  refine Complex.ext_norm_arg h1 (Complex.arg_coe_angle_eq_iff.1 ?_)
  have h0 : backTurns z = backTurns w := congrFun h 0
  rw [backTurns, backTurns, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-k, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hk
  rw [Int.cast_neg, hk]
  field_simp
  ring

/-- The middle circle goes to the line `y = 1/2`. -/
theorem image_sphere_bandAnnulus :
    bandAnnulus δ '' sphere (0 : ℂ) (3 / 2) =
      {q | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} := by
  have key : ∀ z ∈ sphere (0 : ℂ) (3 / 2), bandAnnulus δ z =
      coordPoint (backTurns z) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun z hz => by
    rw [bandAnnulus, show 2 * ‖z‖ - 3 = 0 by simp at hz; linarith, mul_zero, add_zero]
  refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun q hq => ?_
  · show bandAnnulus δ z 1 = _
    rw [key z hz]
    rfl
  · obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (q 0)
    have hmem : ((3 / 2 : ℝ) : ℂ) * Complex.exp ((-(2 * Real.pi * a) : ℝ) * Complex.I) ∈
        sphere (0 : ℂ) (3 / 2) := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real]
      norm_num
    refine ⟨_, hmem, ?_⟩
    have h32 : backTurns ((3 / 2 : ℝ) : ℂ) = 0 := by
      rw [backTurns, Complex.arg_ofReal_of_nonneg (by norm_num)]
      simp
    rw [key _ hmem, backTurns_mul (by norm_num) (Complex.exp_ne_zero _), h32, zero_add,
      backTurns_exp, ← show q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) from hq,
      show (-(-(2 * Real.pi * a) / (2 * Real.pi)) : ℝ) = a by field_simp]
    exact (congrArg (fun b => coordPoint b (q 1)) ha).trans (coordPoint_eta q)

/-- The turn of the annulus read in the band is the twist. -/
theorem bandShear_bandAnnulus (hδ : 0 < δ) (hδ' : δ < 1 / 2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2 \ ball 0 1) :
    bandShear hδ hδ'.le (bandAnnulus δ z) =
      bandAnnulus δ (Surface.Planar.turn 0 (2 * Real.pi) 1 2 z) := by
  obtain ⟨h1, h2⟩ := norm_mem_of_mem_annulus hz
  have hh := height_mem_of_mem_annulus hδ hz
  have hp : Surface.Planar.profile 1 2 ‖z‖ = 2 - ‖z‖ := by
    rw [Surface.Planar.profile, show (2 - ‖z‖) / (2 - 1) = 2 - ‖z‖ by norm_num,
      min_eq_right (by linarith), max_eq_right (by linarith)]
  have hturn : Surface.Planar.turn 0 (2 * Real.pi) 1 2 z =
      z * Complex.exp ((2 * Real.pi * (2 - ‖z‖) : ℝ) * Complex.I) := by
    rw [Surface.Planar.turn, sub_zero, zero_add, hp]
  have hs : bandStep δ (1 / 2 + δ * (2 * ‖z‖ - 3)) = ‖z‖ - 1 := by
    rw [bandStep, show (1 / 2 + δ * (2 * ‖z‖ - 3) - (1 / 2 - δ)) / (2 * δ) = ‖z‖ - 1 by
      field_simp
      ring, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [hturn]
  show coordPoint (backTurns z + _) _ = _
  simp only [show bandAnnulus δ z 1 = ((1 / 2 + δ * (2 * ‖z‖ - 3) : ℝ) : AddCircle (1 : ℝ))
    from rfl]
  rw [bandAnnulus, backTurns_mul (ne_zero_of_mem_annulus hz) (Complex.exp_ne_zero _), backTurns_exp,
    stepGap_coe ⟨by linarith [hh.1], by linarith [hh.2]⟩, hs, ← AddCircle.coe_add,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  congr 2
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨1, ?_⟩
  rw [one_zsmul]
  field_simp
  ring

/-- Outside the band the twist is the identity. -/
theorem bandShear_of_notMem (hδ : 0 < δ) (hδ' : δ < 1 / 2) {q : Manifold.FlatTorus 2}
    (hq : q ∉ bandAnnulus δ '' (closedBall (0 : ℂ) 2 \ ball 0 1)) :
    bandShear hδ hδ'.le q = q := by
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = q 1 :=
    ⟨_, by simpa using (AddCircle.equivIco (1 : ℝ) 0 (q 1)).2, AddCircle.coe_equivIco⟩
  have hout : s ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ s := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (q 0)
    have hb : 0 < 2 * δ := by linarith
    obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ, 1 / 2 + δ * (2 * t - 3) = s ∧ 1 < t ∧ t < 2 :=
      ⟨((s - 1 / 2) / δ + 3) / 2, by field_simp; ring, by
        have : -1 < (s - 1 / 2) / δ := by rw [lt_div_iff₀ hδ]; linarith [hcon.1]
        linarith, by
        have : (s - 1 / 2) / δ < 1 := by rw [div_lt_iff₀ hδ]; linarith [hcon.2]
        linarith⟩
    refine hq ⟨(t : ℂ) * Complex.exp ((-(2 * Real.pi * a) : ℝ) * Complex.I), ?_, ?_⟩
    · rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < t by linarith)]
      exact ⟨ht2.le, not_lt.2 ht1.le⟩
    · have h32 : backTurns (t : ℂ) = 0 := by
        rw [backTurns, Complex.arg_ofReal_of_nonneg (by linarith)]
        simp
      rw [bandAnnulus, backTurns_mul (by exact_mod_cast (show t ≠ 0 by linarith))
          (Complex.exp_ne_zero _), h32, zero_add, backTurns_exp, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < t by linarith), ht, hs',
        show (-(-(2 * Real.pi * a) / (2 * Real.pi)) : ℝ) = a by field_simp]
      exact (congrArg (fun b => coordPoint b (q 1)) ha).trans (coordPoint_eta q)
  show coordPoint _ _ = q
  conv_rhs => rw [← coordPoint_eta q]
  congr 1
  rw [← hs', stepGap_coe hs, ← AddCircle.coe_add, add_sub_cancel, add_eq_left]
  rcases hout with h | h
  · rw [bandStep_of_le hδ h]
    simp
  · rw [bandStep_of_ge hδ h]
    simp

/-- The map of the annulus preserves orientation. -/
theorem preservesOrientationAt_bandAnnulus (hδ : 0 < δ) {z₀ : ℂ} (hz : z₀ ≠ 0) :
    Surface.PreservesOrientationAt (Manifold.FlatTorus.orientation 2) (bandAnnulus δ) z₀ := by
  let k : ℂ → ℂ := fun z => ⟨-(Complex.arg (z / z₀) / (2 * Real.pi)) +
      -(Complex.arg z₀ / (2 * Real.pi)), 1 / 2 + δ * (2 * ‖z‖ - 3)⟩
  have he : (fun z => torusPoint (k z)) =ᶠ[𝓝 z₀] bandAnnulus δ := by
    filter_upwards [eventually_ne_nhds hz] with z hz'
    funext i
    fin_cases i
    · show (((k z).re : ℝ) : AddCircle (1 : ℝ)) = backTurns z
      conv_rhs => rw [← div_mul_cancel₀ z hz, backTurns_mul (div_ne_zero hz' hz) hz]
      rw [backTurns, backTurns, ← AddCircle.coe_add]
    · rfl
  refine Surface.PreservesOrientationAt.congr ?_ he
  refine Surface.PreservesOrientationAt.comp_right (preservesOrientationAt_torusPoint _) ?_
  -- the straight homotopy to a complex affine map
  have hc : (Complex.I / z₀ : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hz
  have hev : ∀ᶠ z in 𝓝 z₀, 0 < (z / z₀).re :=
    ((Complex.continuous_re.comp (continuous_id.div_const z₀)).continuousAt).eventually
      (eventually_gt_nhds (by simp [hz]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine IsOrientationPreservingAt.of_segment
    (BordismPresentation.GenusZero.isOrientationPreservingAt_affine hc 0 z₀) hε
    (by fun_prop) (fun z hz' => ContinuousAt.continuousWithinAt ?_) fun t ht z hz' e => ?_
  · refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
    · exact (((Complex.continuousAt_arg (Or.inl (hball (mem_ball.1 hz')))).comp
        (f := fun w : ℂ => w / z₀)
        (continuous_id.div_const z₀).continuousAt).div_const _).neg.add continuousAt_const
    · exact (continuous_const.add (continuous_const.mul
        ((continuous_const.mul continuous_norm).sub continuous_const))).continuousAt
  · set w : ℂ := z / z₀ with hw
    have hwre : 0 < w.re := hball (mem_ball.1 hz'.1)
    have hzw : z = w * z₀ := (div_mul_cancel₀ z hz).symm
    have hdiff : Complex.I / z₀ * z + 0 - (Complex.I / z₀ * z₀ + 0) = Complex.I * (w - 1) := by
      rw [hw]
      field_simp
      ring
    rw [hdiff] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [k, div_self hz, hzw, mul_div_assoc] at e1 e2
    have him : w.im = 0 := by
      have hpi := Real.two_pi_pos
      rcases lt_trichotomy w.im 0 with h | h | h
      · have ha : Complex.arg w < 0 := Complex.arg_neg_iff.2 h
        rcases ht.2.eq_or_lt with ht1 | ht1
        · subst ht1
          nlinarith [div_neg_of_neg_of_pos ha hpi]
        · nlinarith [mul_nonneg ht.1 (neg_nonneg.2 (div_neg_of_neg_of_pos ha hpi).le),
            mul_pos (sub_pos.2 ht1) (neg_pos.2 h)]
      · exact h
      · have ha : 0 < Complex.arg w := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h0 =>
          h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
        rcases ht.2.eq_or_lt with ht1 | ht1
        · subst ht1
          nlinarith [div_pos ha hpi]
        · nlinarith [mul_nonneg ht.1 (div_pos ha hpi).le, mul_pos (sub_pos.2 ht1) h]
    have hwn : ‖w‖ = w.re := by
      rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [him]), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hwre]
      simp
    rw [hwn] at e2
    have hre : w.re = 1 := by
      by_contra h
      have hfac : ((1 - t) + t * (δ * 2 * ‖z₀‖)) * (w.re - 1) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h' | h'
      · rcases ht.2.eq_or_lt with ht1 | ht1
        · subst ht1
          nlinarith [mul_pos (mul_pos hδ two_pos) (norm_pos_iff.2 hz)]
        · nlinarith [mul_nonneg ht.1 (mul_pos (mul_pos hδ two_pos) (norm_pos_iff.2 hz)).le]
      · exact h (by linarith)
    have hw1 : w = 1 := Complex.ext (by simp [hre]) (by simp [him])
    exact hz'.2 (by rw [hzw, hw1, one_mul]; rfl)

end BordismPresentation.ModularFunctor

end
