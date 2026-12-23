/-
States of two gauge fixings that differ by no value of the master operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Loop
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.ExactPath
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Square
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Value
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms

/-!
# States that differ by no coboundary

The master operator on the state of a unimodular interaction is the sum of the faces in the
interior.  These are different for the two gauge fixings of the interval, which have one master
operator, and the square of this operator vanishes where they are compared.  So the difference of
the states is no value of the operator.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_masterOperator_feynmanState_eq_interiorFaceSum`: the operator on a
  state.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.masterOperator_data`: there is one operator.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.masterOperator_ne`: **the states.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

/-- **The master operator on the state of a unimodular interaction** is the sum of the faces in the
interior. -/
theorem coeff_masterOperator_feynmanState_eq_interiorFaceSum {n : ℕ} {P : PolarisedManifold n}
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι} (hV : V.IsUnimodular)
    {gf : GaugeFixing P} (c : ResidualBases gf) (K : ℕ) (l : List (c.gaugeData.variables ι).Point) :
    PowerSeries.coeff K (masterOperator V c.gaugeData P.boundaryOrientation
        (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) l) =
      interiorFaceSum V K l := by
  have hG := isStokesGaugeData_gaugeData c
  rw [coeff_masterOperator_feynmanState hG K l (fun a => extDeriv_residualFieldForm_gaugeData a)
      (fun τ Γ hΓ hdeg =>
        configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg),
    boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData c) K l, Finset.sum_eq_zero fun r _ => by
      rw [loopRemainder_eq_zero hV hG.deg_le (hG.feynmanStateConverges V), mul_zero], smul_zero]
  abel

/-- **The master operators of two gauge fixings agree** if the difference of the propagators is
negligible at the boundary. -/
theorem masterOperator_transportedBases {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
    {V : Interaction n P.M ι} {gf gf' : GaugeFixing P} (c : ResidualBases gf)
    (h : ∀ y, IsNegligibleAt y (gf'.propagator - gf.propagator))
    (F : List (c.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (QuantisationTheory.BVBFV.transportedBases c gf').gaugeData P.boundaryOrientation
        F = masterOperator V c.gaugeData P.boundaryOrientation F :=
  (QuantisationTheory.BVBFV.masterOperator_withForms_eq (G := c.gaugeData) gf'.propagator
    (fun r => (gf'.repA _ (c.basisA r.1 r.2)).1.1) (fun r => (gf'.repB _ (c.basisB r.1 r.2)).1.1)
      P.boundaryOrientation F).trans
    (QuantisationTheory.BVBFV.masterOperator_withEta_of_negligible (G := c.gaugeData)
      (η := gf.propagator) rfl gf.isPropagator.1 gf'.isPropagator.1 h P.boundaryOrientation F)

namespace GaugeDependence

open IntervalPropagator QuantisationTheory.BVBFV
open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo)

/-- The propagators differ by a smooth function. -/
theorem isSmoothForm_neg_bump :
    Manifold.IsSmoothForm ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (-SecondGauge.bump) := by
  rw [← neg_one_smul ℝ SecondGauge.bump]
  exact SecondGauge.isSmoothForm_bump.const_smul _

/-- They do not differ at the boundary. -/
theorem isNegligibleAt_sub (g : Bool) (y : space.N) :
    IsNegligibleAt y ((gauge g).propagator - gaugeA.propagator) := by
  cases g
  · rw [show (gauge false).propagator - gaugeA.propagator = -SecondGauge.bump from
      sub_sub_cancel_left _ _]
    refine isNegligibleAt_of_isSmoothForm (y := y) isSmoothForm_neg_bump
      (ContinuousAlternatingMap.ext fun v => ?_)
    show -((Manifold.IntervalForms.ends y : ℝ) ^ 2 - Manifold.IntervalForms.ends y) = 0
    rcases y with y | y <;> simp [Manifold.IntervalForms.ends]
  · exact isNegligibleAt_of_eventually_eq_zero (.of_forall fun z _ => sub_self _)

/-- **The two gauge fixings have one master operator.** -/
theorem masterOperator_data (g : Bool)
    (F : List (basesTwo.gaugeData.variables (Fin 6)).Point → StateRing) :
    masterOperator interaction (data g) space.boundaryOrientation F =
      masterOperator interaction basesTwo.gaugeData space.boundaryOrientation F :=
  masterOperator_transportedBases basesTwo (isNegligibleAt_sub g) F

/-- The sum over graphs of a gauge fixing. -/
abbrev state (g : Bool) : List (basesTwo.gaugeData.variables (Fin 6)).Point → StateRing :=
  feynmanState interaction (data g) space.orientation space.boundaryOrientation

/-- **The master operator on the two states**, at the marks. -/
theorem coeff_masterOperator_state (g : Bool) :
    PowerSeries.coeff 2 (masterOperator interaction basesTwo.gaugeData space.boundaryOrientation
      (state g) (marks g)) =
      hbarMonomial (graphFactor * ((faceConstant g : ℤ) : ℂ) * (3 * power g + 1 : ℝ)⁻¹) 2 :=
  (congrArg (PowerSeries.coeff 2) (congrFun (masterOperator_data g (state g)).symm (marks g))).trans
    ((coeff_masterOperator_feynmanState_eq_interiorFaceSum (P := space) (V := interaction)
      (gf := gauge g) TwoVertexNeeded.isUnimodular_interaction
        (transportedBases basesTwo (gauge g)) 2 (marks g)).trans (interiorFaceSum_marks g))

/-- **No value of the master operator joins the two states**, not even up to a factor. -/
theorem masterOperator_ne {φ : List (basesTwo.gaugeData.variables (Fin 6)).Point → StateRing}
    (hφ : φ ∈ formalFunctionals (basesTwo.gaugeData.variables (Fin 6)) StateRing) {z : ℂ}
    (hz : z ≠ 0) (e : ℤ) :
    masterOperator interaction basesTwo.gaugeData space.boundaryOrientation φ ≠
      constantCoefficient z e • (state false - state true) := by
  intro h
  obtain ⟨l, hl⟩ : ∃ l : List (basesTwo.gaugeData.variables (Fin 6)).Point, l = marks true :=
    ⟨_, rfl⟩
  have hstate : ∀ g, PowerSeries.coeff 2 (masterOperator interaction basesTwo.gaugeData
      space.boundaryOrientation (state g) l) =
        hbarMonomial (graphFactor * ((faceConstant g : ℤ) : ℂ) * (3 * power g + 1 : ℝ)⁻¹) 2 :=
    fun g => hl ▸ coeff_masterOperator_state g
  have hsquare : PowerSeries.coeff 2 (masterOperator interaction basesTwo.gaugeData
      space.boundaryOrientation (masterOperator interaction basesTwo.gaugeData
        space.boundaryOrientation φ) l) = 0 :=
    coeff_two_masterOperator_masterOperator (V := interaction) (G := basesTwo.gaugeData) rfl hφ
      fun F hF => hl ▸ collapseTerm_marks true hF
  have hlinear := (isFiniteLinear_masterOperator_of_all interaction basesTwo.gaugeData
    space.boundaryOrientation l).1
  have hne : hbarMonomial z e ≠ 0 :=
    (((isUnit_iff_ne_zero.2 hz).map _).mul (LaurentPolynomial.isUnit_T e)).ne_zero
  rw [h, StateScaling.masterOperator_smul, Pi.smul_apply, smul_eq_mul, constantCoefficient,
    PowerSeries.coeff_C_mul] at hsquare
  have hdiff := (mul_eq_zero.1 hsquare).resolve_left hne
  rw [hlinear.map_sub, map_sub, sub_eq_zero, hstate, hstate] at hdiff
  have hsign : ∀ s s' : ℤˣ, graphFactor * ((s : ℤ) : ℂ) * (3 * (2 : ℕ) + 1 : ℝ)⁻¹ ≠
      graphFactor * ((s' : ℤ) : ℂ) * (3 * (1 : ℕ) + 1 : ℝ)⁻¹ := fun s s' hs => by
    rw [mul_assoc, mul_assoc] at hs
    have hs' := mul_left_cancel₀ graphFactor_ne_zero hs
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
      norm_num at hs'
  exact hsign _ _ (SecondGauge.eq_of_hbarMonomial_eq hdiff)

end GaugeDependence

end FurtherTheorems.BVBFVGluing

end
