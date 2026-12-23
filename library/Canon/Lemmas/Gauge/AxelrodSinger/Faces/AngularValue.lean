/-
The angular form of a direction that is linear in a difference of offsets.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.LocalTransgression
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueAngular
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataSymmetry
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceFormsShape

/-!
# The value of the angular form

The angular form of a direction `L (π y) (δ y)`, with a connection pulled back by `π`, depends on
two vectors only through the direction, its two velocities, the values of the connection and its
differential at `π y`.  That value follows multiples of the direction by their sign and kills a
radial velocity without motion of the place.

## Main definitions

* `Gauge.AxelrodSinger.angularValue`: the value.

## Main results

* `Gauge.AxelrodSinger.angularForm_linearDirection`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Manifold3.KKT (anomalyConstant directionDeriv)

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The value of the angular form on two vectors from the direction `d`, its velocities `ξ`, `η`,
the connection `a`, `b` on the two vectors and its differential `c` on the pair. -/
def angularValue (d ξ η a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Manifold.solidAngleForm d ![ξ, η] +
    anomalyConstant *
      ((∑ i, d i / ‖d‖ * c i) + (⟪directionDeriv d ξ, b⟫ - ⟪a, directionDeriv d η⟫))

/-- A multiple of the direction multiplies the value by the sign. -/
theorem angularValue_smul {σ : ℝ} (hσ : σ ≠ 0) (d ξ η a b c : EuclideanSpace ℝ (Fin 3)) :
    angularValue (σ • d) (σ • ξ) (σ • η) a b c = Real.sign σ * angularValue d ξ η a b c := by
  have hs : σ / |σ| = Real.sign σ := by
    rcases hσ.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self hσ]
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self hσ]
  simp only [angularValue, Manifold3.KKT.solidAngleForm_smul hσ,
    Manifold3.KKT.directionDeriv_smul hσ, real_inner_smul_left, real_inner_smul_right,
    PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_div_mul_comm, hs,
    Fin.sum_univ_three]
  ring

/-- A radial velocity with no motion of the place gives zero. -/
theorem angularValue_radial {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) (r : ℝ)
    (η b : EuclideanSpace ℝ (Fin 3)) : angularValue d (r • d) η 0 b 0 = 0 := by
  have h : directionDeriv d d = 0 := by
    have hn := norm_ne_zero_iff.2 hd
    rw [Manifold3.KKT.directionDeriv_apply, real_inner_self_eq_norm_sq, ← sub_smul]
    rw [show ‖d‖⁻¹ - (‖d‖ ^ 3)⁻¹ * ‖d‖ ^ 2 = 0 by field_simp; ring, zero_smul]
  simp [angularValue, Manifold3.KKT.solidAngleForm_radial, h]

/-- The differential of the normalisation of a vector. -/
theorem hasFDerivAt_inv_norm_smul {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹ • v)
      (directionDeriv d).toContinuousLinearMap d := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖) (‖d‖⁻¹ • innerSL ℝ d) d := by
    have h := ((hasStrictFDerivAt_norm_sq d).hasFDerivAt).sqrt (pow_ne_zero 2 hn)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun v => (Real.sqrt_sq (norm_nonneg v)).symm)
    ext v
    simp only [Real.sqrt_sq (norm_nonneg d), smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have h2 := ((hasFDerivAt_inv hn).comp d h1).smul (hasFDerivAt_id d)
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Manifold3.KKT.directionDeriv_apply]
  module

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- **The angular form of a direction linear in a difference.** -/
theorem angularForm_linearDirection (π : P →L[ℝ] Q) (δ : P →L[ℝ] EuclideanSpace ℝ (Fin 3))
    {L : Q → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {A : Q → Q →L[ℝ] EuclideanSpace ℝ (Fin 3)} {y : P} (hL : DifferentiableAt ℝ L (π y))
    (hA : DifferentiableAt ℝ A (π y)) (h0 : L (π y) (δ y) ≠ 0) (X Z : P) :
    angularForm (fun y => L (π y) (δ y)) (fun y => (A (π y)).comp π) y ![X, Z] =
      angularValue (L (π y) (δ y)) (fderiv ℝ L (π y) (π X) (δ y) + L (π y) (δ X))
        (fderiv ℝ L (π y) (π Z) (δ y) + L (π y) (δ Z)) (A (π y) (π X)) (A (π y) (π Z))
        (fderiv ℝ A (π y) (π X) (π Z) - fderiv ℝ A (π y) (π Z) (π X)) := by
  set G : P → E₃ := fun y => L (π y) (δ y) with hG
  set d := G y
  have hGd : HasFDerivAt G
      ((L (π y)).comp δ + ((fderiv ℝ L (π y)).comp π).flip (δ y)) y :=
    (hL.hasFDerivAt.comp y π.hasFDerivAt).clm_apply δ.hasFDerivAt
  have hN := (hasFDerivAt_inv_norm_smul (d := d) h0).comp y hGd
  have hprim : ∀ v : P, HasFDerivAt
      (fun z => ⟪‖G z‖⁻¹ • G z, A (π z) (π v)⟫)
      ((fderivInnerCLM ℝ (‖d‖⁻¹ • d, A (π y) (π v))).comp
        (((directionDeriv d).toContinuousLinearMap.comp
          ((L (π y)).comp δ + ((fderiv ℝ L (π y)).comp π).flip (δ y))).prod
            (((fderiv ℝ A (π y)).comp π).flip (π v)))) y := fun v =>
    hN.inner ℝ (((hA.hasFDerivAt.comp y π.hasFDerivAt).clm_apply (hasFDerivAt_const (π v) y)).congr_fderiv
      (by simp))
  have hdiff : DifferentiableAt ℝ (angularPrimitive G fun z => (A (π z)).comp π) y :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := ℝ)
      (0 : Fin 1)).differentiableAt.comp y
      (((innerSL ℝ (E := E₃)).differentiableAt.comp y hN.differentiableAt).clm_comp
        ((hA.comp y π.differentiableAt).clm_comp (differentiableAt_const π)))
  have hval : ∀ v : P, (fun z => angularPrimitive G (fun z => (A (π z)).comp π) z ![v]) =
      fun z => ⟪‖G z‖⁻¹ • G z, A (π z) (π v)⟫ := fun v => funext fun z => by
    simp [angularPrimitive, real_inner_smul_left]
  have r0 : Fin.removeNth (0 : Fin 2) ![X, Z] = ![Z] := by funext j; fin_cases j; rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![X, Z] = ![X] := by funext j; fin_cases j; rfl
  rw [angularForm_eq]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [_root_.extDeriv_apply hdiff, Fin.sum_univ_two, r0, r1]
  rw [hval Z, hval X, (hprim Z).fderiv, (hprim X).fderiv, hGd.fderiv]
  have e : ∀ T : P →L[ℝ] E₃, (⇑T ∘ ![X, Z]) = ![T X, T Z] := fun T => by
    funext i; fin_cases i <;> rfl
  rw [e]
  have hsum : ∀ c : E₃, ∑ i, d i / ‖d‖ * c i = ‖d‖⁻¹ * ⟪d, c⟫ := fun c => by
    rw [Manifold3.KKT.inner_eq_sum, Fin.sum_univ_three]; ring
  change _ = angularValue d _ _ _ _ _
  rw [angularValue, hsum, inner_sub_right]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    LinearMap.coe_toContinuousLinearMap', real_inner_smul_left, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, add_comm (L (π y) (δ X)), add_comm (L (π y) (δ Z)), Matrix.cons_val_zero,
    Matrix.cons_val_one, real_inner_comm (A (π y) (π X)), one_smul, neg_smul]
  ring

end Gauge.AxelrodSinger

end
