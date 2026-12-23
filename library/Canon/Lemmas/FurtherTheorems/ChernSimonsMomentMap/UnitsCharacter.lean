/-
Characters of the gauge group of the real units over the torus as lifts to the trivial line.
-/
import Canon.Lemmas.ChernSimons.FrameTransport
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.AdditiveCharacter
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.UnitsSections

/-!
# Lifts of the gauge action by a character

An additive function `a` on the reals gives a gauge transformation of `T² × ℝˣ` with the multiplier
`u` the character `exp (2πi a(log |u(0)|))`. Multiplication by it is a lift of the gauge action to
the trivial line with the trivial connection exactly when `a` is continuous. Along a path of gauge
transformations with the velocity `ζ` the character of `a(t) = s t` has the derivative `2πi s ζ(0)`.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.hasVelocity_expPath`: the multiplications by `exp t`.
* `FurtherTheorems.ChernSimonsMomentMap.isInvariantLift_additive_iff`: the lifts.
* `FurtherTheorems.ChernSimonsMomentMap.IsCharacterLift`: the lift for `a(t) = s t`.
* `FurtherTheorems.ChernSimonsMomentMap.hasDerivAt_character`
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons ChernSimons.UnitsTorus ChernSimons.UnitsGauge ChernSimons.SurfaceBundle
open FurtherTheorems.ClassicalChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] PrincipalBundle.rightMulAction

/-- The multiplications by `exp t` have the velocity one. -/
theorem hasVelocity_expPath :
    HasVelocity (P := torusUnits ℝ) expPath (conjSection fun _ => (1 : ℝ)) :=
  hasVelocity_leftMul (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    Real.contDiff_exp.contMDiff) (Units.ext Real.exp_zero)
      (by simpa using Real.hasDerivAt_exp 0)

/-- **The lift by a character** preserves the metric and the trivial connection and is smooth, so
that it is a lift of the gauge action, exactly when the additive function is continuous. -/
theorem isInvariantLift_additive_iff (a : ℝ →+ ℝ) :
    IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport fun _ => 0) (IsAdditiveLift a) ↔ Continuous a := by
  refine ⟨fun h => ?_, fun ha => ⟨isUnitaryConnection_phase fun _ _ _ _ _ _ _ _ _ => contDiff_const,
    fun φ A => exists_isPullback φ A, fun φ A' A _ => exists_isAdditiveLift a φ A' A,
    fun φ ψ χ A'' A' A hχ h h' =>
      ⟨IsPullback.trans hχ h h', fun _ _ _ => IsAdditiveLift.comp_eq hχ⟩,
    fun V _ _ _ φ γ' γ σ' σ hφ _ _ _ hQ hs c hc => ?_,
    fun φ γ' γ hγ' hγ _ _ _ _ _ _ _ => IsAdditiveLift.comp_transport hγ' hγ⟩⟩
  · obtain ⟨γ, -, hγ⟩ := exists_pullbackPath hasVelocity_expPath.zero_apply (constant (R := ℝ) 0)
    have hs := h.2.2.2.2.1 ℝ expPath γ (fun _ => γ 0) (fun t => additiveCharacter a (expPath t))
      (fun _ => 1) contMDiff_expPath (isSmoothFamily_gaugePath contMDiff_expPath hγ)
      ((γ 0).2.contMDiff.comp contMDiff_snd) hγ (fun t Ψ hΨ => by rw [hΨ]; exact mul_one _)
      fun _ _ => contDiff_const
    exact continuous_of_contDiff_expPath (hs id contDiff_id)
  · have e : σ' = fun v => additiveCharacter a (φ v) * σ v := funext fun v => (hQ v _ rfl).symm
    rw [e]
    exact ((contDiff_additiveCharacter ha hφ).comp hc).mul (hs c hc)

/-- The character `exp (2πi s log |u(0)|)` of a gauge transformation. -/
abbrev character (s : ℝ) : (torusUnits ℝ).Gauge → ℂ :=
  additiveCharacter (AddMonoidHom.mulLeft s)

/-- The map of trivial lines is the multiplication by this character. -/
abbrev IsCharacterLift (s : ℝ) (φ : (torusUnits ℝ).Gauge) (A' A : (torusUnits ℝ).Connection)
    (Ψ : ℂ →ₗ[ℂ] ℂ) : Prop :=
  IsAdditiveLift (AddMonoidHom.mulLeft s) φ A' A Ψ

/-- The lift by this character preserves the metric and the trivial connection. -/
theorem isInvariantLift_character (s : ℝ) :
    IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport fun _ => 0) (IsCharacterLift s) :=
  (isInvariantLift_additive_iff _).2 (continuous_const_mul s)

/-- **The derivative of the character** along a path of gauge transformations is `2πi s` times the
value of the velocity at the base point. -/
theorem hasDerivAt_character (s : ℝ) {Φ : ℝ → (torusUnits ℝ).Gauge}
    {ζ : (torusUnits ℝ).bundle.E → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ} (h : HasVelocity Φ ζ) :
    HasDerivAt (fun t => character s (Φ t))
      (2 * Real.pi * Complex.I * ((s * @id ℝ (ζ (unitSection 0)) : ℝ) : ℂ)) 0 := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (torusUnits ℝ).IQ ∞ fun t => (Φ t).toDiffeomorph (unitSection 0) :=
    h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => unitMultiplier (Φ t) 0) 0 :=
    (contMDiff_snd.comp hs).mdifferentiableAt (by simp)
  have h0 : unitMultiplier (Φ 0) 0 = 1 := congrArg Prod.snd (h.zero_apply (unitSection 0))
  have hd : HasDerivAt (fun t => (unitMultiplier (Φ t) 0 : ℝ)) (@id ℝ (ζ (unitSection 0))) 0 := by
    have h1 := Units.mfderiv_val_comp_apply hu (1 : ℝ)
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => unitMultiplier (Φ t) 0) 0 (1 : ℝ) : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) (torusUnits ℝ).IQ (fun t => (Φ t).toDiffeomorph (unitSection 0)) 0
          (1 : ℝ) : Plane × ℝ).2 := by
      have h := mfderiv_comp_apply (g := (Prod.snd : FlatTorus 2 × ℝˣ → ℝˣ))
        (f := fun t => (Φ t).toDiffeomorph (unitSection 0)) (0 : ℝ) mdifferentiableAt_snd
        (hs.mdifferentiableAt (by simp)) (1 : ℝ)
      refine h.trans ?_
      erw [mfderiv_snd]
      rfl
    have h3 : (mfderiv 𝓘(ℝ, ℝ) (torusUnits ℝ).IQ (fun t => (Φ t).toDiffeomorph (unitSection 0)) 0
        (1 : ℝ) : Plane × ℝ).2 = 1 * @id ℝ (ζ (unitSection 0)) :=
      congrArg (fun v : Plane × ℝ => v.2)
        ((h.mfderiv_eq (unitSection 0)).trans (mfderiv_orbit_product (R := ℝ) (unitSection 0) _))
    have h4 : DifferentiableAt ℝ (fun t => (unitMultiplier (Φ t) 0 : ℝ)) 0 :=
      ((Units.contMDiff_val.comp (contMDiff_snd.comp hs)).contDiff.differentiable (by simp)) 0
    refine h4.hasDerivAt.congr_deriv ?_
    rw [mfderiv_eq_fderiv] at h1
    exact h1.symm.trans (h2.trans (h3.trans (one_mul _)))
  have hl := (hd.log (Units.ne_zero _)).const_mul s
  rw [h0, Units.val_one, div_one] at hl
  have he := ((hl.ofReal_comp).const_mul (2 * Real.pi * Complex.I)).cexp
  refine he.congr_deriv ?_
  rw [h0]
  simp

/-- The value `ζ(0, 1)` of the sections of the adjoint bundle. -/
def unitValue (S : Submodule ℝ ((torusUnits ℝ).bundle.E → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) :
    S →ₗ[ℝ] ℝ where
  toFun ζ := @id ℝ (ζ.1 (unitSection 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FurtherTheorems.ChernSimonsMomentMap
