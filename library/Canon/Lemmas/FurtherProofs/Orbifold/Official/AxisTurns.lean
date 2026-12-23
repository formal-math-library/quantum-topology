/-
Rotations of three-space by their columns, and turns about the first axis.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Rotations
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Phase

/-!
# Turns about the first axis

A rotation of three-space is determined by its first two columns.  The rotations which fix the first
axis are the turns, and the angle of a turn depends continuously on it.

## Main definitions

* `FurtherProofs.Orbifold.Official.columnMap c e`: the map with the columns `c`, `e`, `c × e`.
* `FurtherProofs.Orbifold.Official.axisValue T`: the angle of a turn, as a complex number.
* `FurtherProofs.Orbifold.Official.halfRoot`: square roots of most points of the circle.

## Main results

* `FurtherProofs.Orbifold.Official.turn_phase_axisValue`: rotations which fix the first axis.
-/

open scoped Topology RealInnerProductSpace
open Set InstantonWeb Gauge.CylinderDecay
open GaugeAnalysis.SphereMarking
open GaugeAnalysis.Marking (isRotation_iff_isRot)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-! ### Columns -/

/-- The linear map with the columns `c`, `e` and `c × e`. -/
def columnMap (c e : EuclideanSpace ℝ (Fin 3)) : End3 :=
  (EuclideanSpace.proj 0).smulRight c + (EuclideanSpace.proj 1).smulRight e +
    (EuclideanSpace.proj 2).smulRight (br c e)

/-- The values of the map. -/
theorem columnMap_apply (c e v : EuclideanSpace ℝ (Fin 3)) :
    columnMap c e v = v 0 • c + v 1 • e + v 2 • br c e := rfl

/-- The first column. -/
theorem columnMap_single (c e : EuclideanSpace ℝ (Fin 3)) : columnMap c e (.single 0 1) = c := by
  simp [columnMap_apply]

/-- The map is a rotation if the two columns are orthonormal. -/
theorem isRotation_columnMap {c e : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (he : ‖e‖ = 1)
    (h : ⟪c, e⟫ = 0) : IsRotation (columnMap c e) := by
  have h1 : ⟪br c e, c⟫ = 0 := by rw [inner_br_left, br_self, inner_zero_right, neg_zero]
  have h2 : ⟪br c e, e⟫ = 0 := by rw [inner_br_cycle, br_self, inner_zero_left]
  have h3 : ⟪br c e, br c e⟫ = 1 := by
    have h4 : ⟪br c e, br c e⟫ = ⟪c, c⟫ * ⟪e, e⟫ - ⟪c, e⟫ ^ 2 := by
      simp only [PiLp.inner_apply, br_apply_apply, Fin.sum_univ_three, RCLike.inner_apply,
        conj_trivial, Fin.isValue, zero_add, Fin.reduceAdd]
      ring
    rw [h4, h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc, he]
    norm_num
  refine isRotation_iff_isRot.2 (isRot_of_isometry (fun v w => ?_) ?_)
  · simp only [columnMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hc, he, h, h1, h2, h3,
      real_inner_comm c e, real_inner_comm (br c e)]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  · have h4 : columnMap c e (.single 1 1) = e := by simp [columnMap_apply]
    have h5 : columnMap c e (.single 2 1) = br c e := by simp [columnMap_apply]
    rw [tripleProduct, columnMap_single, h4, h5, h3]
    exact one_pos

/-- The map depends continuously on the columns. -/
theorem continuousAt_columnMap {X : Type*} [TopologicalSpace X] {c e : X → EuclideanSpace ℝ (Fin 3)}
    {x : X} (hc : ContinuousAt c x) (he : ContinuousAt e x) :
    ContinuousAt (fun y => columnMap (c y) (e y)) x := by
  unfold columnMap
  have h1 (k : Fin 3) {f : X → EuclideanSpace ℝ (Fin 3)} (hf : ContinuousAt f x) :
      ContinuousAt (fun y => (EuclideanSpace.proj k : _ →L[ℝ] ℝ).smulRight (f y)) x :=
    ((ContinuousLinearMap.smulRightL ℝ _ _ (EuclideanSpace.proj k)).continuous.continuousAt).comp hf
  exact ((h1 0 hc).add (h1 1 he)).add (h1 2 ((br.continuous.continuousAt.comp hc).clm_apply he))

/-- Rotations act on the columns. -/
theorem mul_columnMap {h : End3} (hh : IsRotation h) (c e : EuclideanSpace ℝ (Fin 3)) :
    h * columnMap c e = columnMap (h c) (h e) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show h (columnMap c e v) = _
  simp [columnMap_apply, (isRotation_iff_isRot.1 hh).map_br]

/-- The half turn changes the sign of the second column. -/
theorem columnMap_neg (c e : EuclideanSpace ℝ (Fin 3)) :
    columnMap c (-e) = columnMap c e * turn (phase (-1)) := by
  rw [turn_phase (by simp)]
  refine ContinuousLinearMap.ext fun v => ?_
  show _ = columnMap c e (_)
  simp [columnMap_apply, FlatModel.ofMatrix_apply, Matrix.diagonal]

/-- The angle of a rotation about the first axis, as a complex number. -/
def axisValue (T : End3) : ℂ := ⟨T (.single 1 1) 1, T (.single 1 1) 2⟩

/-- The angle depends continuously on the map. -/
theorem continuous_axisValue : Continuous axisValue := by
  have h (k : Fin 3) : Continuous fun T : End3 => T (.single 1 1) k := by fun_prop
  have h1 : axisValue = fun T => (T (.single 1 1) 1 : ℂ) + (T (.single 1 1) 2 : ℂ) * Complex.I :=
    funext fun T => Complex.mk_eq_add_mul_I _ _
  rw [h1]
  exact (Complex.continuous_ofReal.comp (h 1)).add
    ((Complex.continuous_ofReal.comp (h 2)).mul continuous_const)

/-- A rotation which fixes the first axis is a turn. -/
theorem turn_phase_axisValue {T : End3} (hT : IsRotation T) (h : T (.single 0 1) = .single 0 1) :
    ‖axisValue T‖ = 1 ∧ turn (phase (axisValue T)) = T := by
  have hr := isRotation_iff_isRot.1 hT
  have h0 : T (.single 1 1) 0 = 0 := by
    have h1 := hr.inner_map (.single 0 1) (.single 1 1)
    rw [h, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h1
    simpa using h1
  have h2 : ‖axisValue T‖ = 1 := by
    have h3 := hr.norm_map (.single 1 1)
    have h4 : ‖T (.single 1 1)‖ ^ 2 = 1 := by rw [h3]; simp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0] at h4
    have h5 : ‖axisValue T‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [axisValue]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  refine ⟨h2, ?_⟩
  have h6 : columnMap (.single 0 1) (.single 1 1) = 1 := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
    fin_cases k <;> simp [columnMap_apply, br_apply_apply]
  have h7 : T = columnMap (.single 0 1) (T (.single 1 1)) := by
    have h8 := mul_columnMap hT (.single 0 1) (.single 1 1)
    rwa [h6, mul_one, h] at h8
  rw [turn_phase (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero)), h2]
  conv_rhs => rw [h7]
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
  fin_cases k <;> simp [columnMap_apply, br_apply_apply, FlatModel.ofMatrix_apply, Matrix.diagonal,
    FlatModel.generator, Fin.sum_univ_three, axisValue, h0] <;> ring

/-- The angle of a turn. -/
theorem axisValue_turn (z : Circle) : axisValue (turn z) = z := by
  refine Complex.ext ?_ ?_ <;>
    simp [axisValue, turn, FlatModel.ofMatrix_apply, Matrix.diagonal, FlatModel.generator]

/-- A turn determines its angle. -/
theorem turn_injective : Function.Injective turn := fun z w h =>
  Circle.ext (by rw [← axisValue_turn, h, axisValue_turn])

/-- Turns fix the first axis. -/
theorem turn_single (z : Circle) : turn z (.single 0 1) = .single 0 1 := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [turn, FlatModel.ofMatrix_apply, Matrix.diagonal, FlatModel.generator]

/-- The phase is continuous off zero. -/
theorem continuousAt_phase {u : ℂ} (hu : u ≠ 0) : ContinuousAt phase u := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have h : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) u :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt (by simpa)
  refine h.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hu] with w hw
  exact (coe_phase hw).symm

/-- The turn depends continuously on the point of the circle. -/
theorem continuous_turn : Continuous turn := by
  have h1 : Continuous fun z : Circle => (z : ℂ).re := by fun_prop
  have h2 : Continuous fun z : Circle => (z : ℂ).im := by fun_prop
  exact (continuous_const.add (h1.smul continuous_const)).add (h2.smul continuous_const)

/-- The phase of the opposite number. -/
theorem phase_neg {u : ℂ} (hu : u ≠ 0) : phase (-u) = phase (-1) * phase u := by
  rw [← phase_mul (by simp) hu, neg_one_mul]

/-! ### Square roots -/

/-- A square root on the circle without two points. -/
def halfRoot (z : Circle) : Circle :=
  root (decide (0 < (z : ℂ).re)) z

/-- Off two points the root is continuous. -/
theorem continuousAt_halfRoot {z : Circle} (hz : (z : ℂ).re ≠ 0) : ContinuousAt halfRoot z := by
  have hc : Continuous fun w : Circle => (w : ℂ).re := by fun_prop
  rcases hz.lt_or_gt with h | h
  · have h1 : z ∈ slitCircle false := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      simpa using h
    refine ((continuousOn_root false).continuousAt
      ((isOpen_slitCircle _).mem_nhds h1)).congr ?_
    filter_upwards [(isOpen_Iio.preimage hc).mem_nhds h] with w hw
    rw [halfRoot, decide_eq_false (not_lt.2 (le_of_lt hw))]
  · have h1 : z ∈ slitCircle true :=
      Complex.mem_slitPlane_iff.2 (Or.inl h)
    refine ((continuousOn_root true).continuousAt
      ((isOpen_slitCircle _).mem_nhds h1)).congr ?_
    filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds h] with w hw
    rw [halfRoot, decide_eq_true (show 0 < (w : ℂ).re from hw)]

end FurtherProofs.Orbifold.Official
