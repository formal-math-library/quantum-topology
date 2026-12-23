/-
Full turns of a boundary condition in one complex direction.
-/
import Canon.Lemmas.KnotContact.SourceCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedSections

/-!
# Full turns

The factor of a full turn is smooth on the half plane, one far out and zero at `i` alone, where it
is holomorphic.  So multiplication by it in one complex direction carries the equation
`∂ξ/∂x + i ∂ξ/∂y = 0` to one whose term of order zero vanishes near `i` and far out.

## Main definitions

* `KnotContact.turnDbar`: the image of the factor under the Cauchy-Riemann operator.

## Main results

* `KnotContact.turnFactor_ne_zero`, `KnotContact.turnFactor_of_le`: the zero of the factor.
* `KnotContact.gaugePotential_fullTurn_apply`: the term of order zero.
* `KnotContact.dbarOperator_fullTurn`: the operator after a full turn.
-/

open Set Filter Topology Metric
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

open ScaledHalfPlane (uniqueDiffOn_upperHalf)

theorem add_I_ne_zero_of_mem {z : ℂ} (hz : z ∈ upperHalf) : z + I ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 ≤ z.im := hz
  simp at h1
  linarith

theorem turnFactor_of_le {z : ℂ} (hz : z ∈ upperHalf) (h : ‖z‖ ≤ 3) :
    turnFactor z = (z - I) / (z + I) := by
  rw [turnFactor, Real.smoothTransition.one_of_one_le (by linarith),
    eq_div_iff (add_I_ne_zero_of_mem hz)]
  field_simp [add_I_ne_zero_of_mem hz]
  simp
  ring

theorem turnFactor_of_ge {z : ℂ} (h : 4 ≤ ‖z‖) : turnFactor z = 1 := by
  rw [turnFactor, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The factor has one zero. -/
theorem turnFactor_ne_zero {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ I) : turnFactor z ≠ 0 := by
  set t := Real.smoothTransition (4 - ‖z‖) with ht
  intro h0
  have h1 : z = ((2 * t - 1 : ℝ) : ℂ) * I := by
    rw [turnFactor, ← ht] at h0
    field_simp [add_I_ne_zero_of_mem hz] at h0
    push_cast
    linear_combination h0
  have h2 : 0 ≤ 2 * t - 1 := by
    have h3 : 0 ≤ z.im := hz
    rw [h1] at h3
    simpa using h3
  have h4 : ‖z‖ = 2 * t - 1 := by
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h2]
  have h5 : t ≤ 1 := Real.smoothTransition.le_one _
  have h6 : t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  exact h (by rw [h1, h6]; norm_num)

theorem contDiffOn_turnFactor : ContDiffOn ℝ ∞ turnFactor upperHalf := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (4 - ‖z‖) :=
    contDiff_iff_contDiffAt.2 fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
        rw [mem_ball_zero_iff] at hw
        exact Real.smoothTransition.one_of_one_le (by linarith)
      · exact Real.smoothTransition.contDiff.contDiffAt.comp z
          (contDiffAt_const.sub (contDiffAt_norm ℝ hz))
  refine contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.comp h1).contDiffOn.mul ?_)
  exact contDiffOn_const.mul ((contDiffOn_id.add contDiffOn_const).inv fun z hz =>
    add_I_ne_zero_of_mem hz)

variable (e : Module.Basis (Fin 3) ℂ Vec)

theorem fullTurn_apply (z : ℂ) (v : Vec) :
    fullTurn e z v = v + ((turnFactor z - 1) * e.coord 1 v) • e 1 := by
  simp [fullTurn, mul_smul]

theorem coord_fullTurn (z : ℂ) (v : Vec) :
    e.coord 1 (fullTurn e z v) = turnFactor z * e.coord 1 v := by
  rw [fullTurn_apply, map_add, map_smul]
  simp
  ring

theorem contDiffOn_fullTurn : ContDiffOn ℝ ∞ (fullTurn e) upperHalf :=
  contDiffOn_const.add ((contDiffOn_turnFactor.sub contDiffOn_const).smul contDiffOn_const)

theorem isIdFarOut_fullTurn : IsIdFarOut (fullTurn e) :=
  ⟨4, fun z _ h => ContinuousLinearMap.ext fun v => by
    rw [fullTurn_apply, turnFactor_of_ge h]
    simp⟩

theorem bijective_fullTurn {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ I) :
    Function.Bijective (fullTurn e z) := by
  have h0 := turnFactor_ne_zero hz h
  refine Function.bijective_iff_has_inverse.2
    ⟨fun v => v + (((turnFactor z)⁻¹ - 1) * e.coord 1 v) • e 1, fun v => ?_, fun v => ?_⟩
  · dsimp only
    rw [coord_fullTurn, fullTurn_apply, add_assoc, ← add_smul, add_eq_left]
    convert zero_smul ℂ (e 1)
    field_simp
    ring
  · rw [fullTurn_apply, map_add, map_smul, add_assoc, ← add_smul, add_eq_left]
    convert zero_smul ℂ (e 1)
    simp
    field_simp
    ring

theorem isInvertible_fullTurn {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ I) :
    (fullTurn e z).IsInvertible :=
  isInvertible_of_bijective (bijective_fullTurn e hz h)

theorem fullTurn_inverse_apply {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ I) (v : Vec) :
    (fullTurn e z).inverse v = v + (((turnFactor z)⁻¹ - 1) * e.coord 1 v) • e 1 := by
  have h0 := turnFactor_ne_zero hz h
  refine (bijective_fullTurn e hz h).1 ?_
  rw [(isInvertible_fullTurn e hz h).self_apply_inverse, fullTurn_apply, map_add, map_smul,
    add_assoc, ← add_smul, eq_comm, add_eq_left]
  convert zero_smul ℂ (e 1)
  simp
  field_simp
  ring

/-- At its zero the full turn is not invertible. -/
theorem fullTurn_inverse_I : (fullTurn e I).inverse = 0 := by
  refine ContinuousLinearMap.inverse_of_not_isInvertible fun h => ?_
  have h0 : turnFactor I = 0 := by
    rw [turnFactor_of_le (show 0 ≤ I.im by simp) (by simp), sub_self, zero_div]
  have h1 : fullTurn e I (e 1) = fullTurn e I 0 := by
    rw [fullTurn_apply, h0]
    simp
  exact e.ne_zero 1 (h.injective h1)

/-- The image of the factor under the Cauchy-Riemann operator. -/
def turnDbar (z : ℂ) : ℂ :=
  fderivWithin ℝ turnFactor upperHalf z 1 + I * fderivWithin ℝ turnFactor upperHalf z I

theorem turnDbar_of_lt {z : ℂ} (hz : z ∈ upperHalf) (h : ‖z‖ < 3) : turnDbar z = 0 := by
  obtain ⟨c, h1⟩ : ∃ c, HasDerivAt (fun z => (z - I) / (z + I)) c z :=
    ⟨_, ((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I)
      (add_I_ne_zero_of_mem hz)⟩
  have h2 : turnFactor =ᶠ[𝓝[upperHalf] z] fun z => (z - I) / (z + I) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually_lt_const h)] with w hw hw'
    exact turnFactor_of_le hw hw'.le
  rw [turnDbar, ((h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt.congr_of_eventuallyEq h2
    (turnFactor_of_le hz h.le)).fderivWithin (uniqueDiffOn_upperHalf z hz)]
  simp
  linear_combination c * Complex.I_mul_I

theorem contDiffOn_turnDbar : ContDiffOn ℝ ∞ turnDbar upperHalf := by
  have h1 := contDiffOn_turnFactor.fderivWithin uniqueDiffOn_upperHalf (m := ∞) (by simp)
  exact (h1.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (h1.clm_apply contDiffOn_const))

theorem turnDbar_of_gt {z : ℂ} (h : 4 < ‖z‖) : turnDbar z = 0 := by
  have h1 : turnFactor =ᶠ[𝓝[upperHalf] z] fun _ => 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.eventually_const_lt h)]
      with w hw using turnFactor_of_ge hw.le
  rw [turnDbar, h1.fderivWithin_eq (turnFactor_of_ge h.le)]
  simp

/-- The term of order zero of a full turn. -/
theorem gaugePotential_fullTurn_apply {z : ℂ} (hz : z ∈ upperHalf) (v : Vec) :
    gaugePotential (fun z => (fullTurn e z).inverse) 0 z v =
      -((turnFactor z)⁻¹ * turnDbar z * e.coord 1 v) • e 1 := by
  rcases eq_or_ne z I with rfl | h
  · rw [gaugePotential, fullTurn_inverse_I, ContinuousLinearMap.inverse_zero,
      turnDbar_of_lt hz (by simp)]
    simp
  have h0 := turnFactor_ne_zero hz h
  have h1 : HasFDerivWithinAt turnFactor (fderivWithin ℝ turnFactor upperHalf z) upperHalf z :=
    (contDiffOn_turnFactor.differentiableOn (by simp) z hz).hasFDerivWithinAt
  set A : Vec →L[ℂ] Vec := (e.coord 1).toContinuousLinearMap.smulRight (e 1)
  have h2 := ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt z h1
  have h3 : HasFDerivWithinAt (fun w => (ContinuousLinearMap.id ℂ Vec +
      ((turnFactor w)⁻¹ - 1) • A).restrictScalars ℝ) _ upperHalf z :=
    (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt z
      (((h2.sub_const 1).smul_const A).const_add _)
  have h4 : (fun w => ((fullTurn e w).inverse).restrictScalars ℝ) =ᶠ[𝓝[upperHalf] z] fun w =>
      (ContinuousLinearMap.id ℂ Vec + ((turnFactor w)⁻¹ - 1) • A).restrictScalars ℝ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)]
      with w hw hw'
    refine ContinuousLinearMap.ext fun v => (fullTurn_inverse_apply e hw hw' v).trans ?_
    simp [A, mul_smul]
  rw [gaugePotential, (isInvertible_fullTurn e hz h).inverse_inverse,
    (h3.congr_of_eventuallyEq h4 (h4.self_of_nhdsWithin hz)).fderivWithin
      (uniqueDiffOn_upperHalf z hz)]
  simp [A, fullTurn_apply, turnDbar]
  match_scalars
  field_simp
  ring

/-- Near `i` the term of order zero of a full turn vanishes. -/
theorem gaugePotential_fullTurn_of_lt {z : ℂ} (hz : z ∈ upperHalf) (h : ‖z‖ < 3) :
    gaugePotential (fun z => (fullTurn e z).inverse) 0 z = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [gaugePotential_fullTurn_apply e hz, turnDbar_of_lt hz h]
    simp

/-- Far out the term of order zero of a full turn vanishes. -/
theorem gaugePotential_fullTurn_of_gt {z : ℂ} (hz : z ∈ upperHalf) (h : 4 < ‖z‖) :
    gaugePotential (fun z => (fullTurn e z).inverse) 0 z = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [gaugePotential_fullTurn_apply e hz, turnDbar_of_gt h]
    simp

theorem contDiffOn_gaugePotential_fullTurn :
    ContDiffOn ℝ ∞ (gaugePotential (fun z => (fullTurn e z).inverse) 0) upperHalf := by
  set A : Vec →L[ℝ] Vec := ((e.coord 1).toContinuousLinearMap.smulRight (e 1)).restrictScalars ℝ
  have h1 : ContDiffOn ℝ ∞ (fun z => -((turnFactor z)⁻¹ * turnDbar z)) upperHalf := fun z hz => by
    rcases eq_or_ne z I with rfl | h
    · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (continuous_norm.continuousAt.eventually_lt_const (by simp : ‖I‖ < 3))] with w hw hw'
        rw [turnDbar_of_lt hw hw', mul_zero, neg_zero]
      · rw [turnDbar_of_lt hz (by simp), mul_zero, neg_zero]
    · exact (((contDiffOn_turnFactor z hz).inv (turnFactor_ne_zero hz h)).mul
        (contDiffOn_turnDbar z hz)).neg
  refine (h1.smul (contDiffOn_const (c := A))).congr fun z hz => ContinuousLinearMap.ext fun v => ?_
  rw [gaugePotential_fullTurn_apply e hz]
  simp [A, mul_smul]

/-- **The operator after a full turn**: the full turn carries the equation without a term of order
zero to the turned one. -/
theorem dbarOperator_fullTurn {ξ : ℂ → Vec} (hξ : ContDiffOn ℝ ∞ ξ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential (fun z => (fullTurn e z).inverse) 0)
        (frameMul (fullTurn e) ξ) =
      frameMul (fullTurn e) (dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ) := by
  funext z
  by_cases hz : z ∈ upperHalf
  swap
  · have hz' : z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) := by rwa [puncturedHalf_elim0]
    rw [frameMul_apply, dbarOperator, dbarOperator, if_neg hz', if_neg hz', map_zero]
  have h1 : HasFDerivWithinAt turnFactor (fderivWithin ℝ turnFactor upperHalf z) upperHalf z :=
    (contDiffOn_turnFactor.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have h2 := (hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (fun w => ξ w + ((turnFactor w - 1) * e.coord 1 (ξ w)) • e 1) _
      upperHalf z := h2.add (((h1.sub_const 1).mul
        (((e.coord 1).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasFDerivWithinAt z
          h2)).smul_const (e 1))
  have h4 : frameMul (fullTurn e) ξ =
      fun w => ξ w + ((turnFactor w - 1) * e.coord 1 (ξ w)) • e 1 :=
    funext fun w => fullTurn_apply e w (ξ w)
  have h5 : (turnFactor z)⁻¹ * turnDbar z * (turnFactor z * e.coord 1 (ξ z)) =
      turnDbar z * e.coord 1 (ξ z) := by
    rcases eq_or_ne z I with rfl | h
    · rw [turnDbar_of_lt hz (by simp)]
      ring
    · field_simp [turnFactor_ne_zero hz h]
  rw [frameMul_apply, dbarOperator_apply _ _ hz, frameMul_apply, dbarOperator_apply _ _ hz,
    gaugePotential_fullTurn_apply e hz, coord_fullTurn, h5, h4,
    h3.fderivWithin (uniqueDiffOn_upperHalf z hz), fullTurn_apply]
  simp [turnDbar]
  module

end KnotContact

end
