/-
Variations that do not change the integrals of a phase atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasOrbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFunction

/-!
# Variations that do not change the integrals

A variation of a pair along which the derivatives of the integrals of a phase atlas vanish, for all
test functions, is tangent to the gauge orbit.

## Main results

* `FurtherProofs.MonopoleKnot.deriv_eq_zero_of_forall_integral_inner`: functions of the time.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_orbitDirection`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The derivative of a spinor multiplied by a number of modulus one. -/
theorem hasDerivAt_spinorSMul_exp (n : Fin 3 → ℝ) {τ : ℝ → ℝ} {τ' t : ℝ} (hτ : HasDerivAt τ τ' t)
    {ψ : ℝ → ℍ[ℝ]} {ψ' : ℍ[ℝ]} (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s => spinorSMul n (Complex.exp (τ s * Complex.I)) (ψ s))
      (spinorSMul n (Complex.exp (τ t * Complex.I)) ψ' +
        τ' • spinorSMul n (Complex.exp (τ t * Complex.I) * Complex.I) (ψ t)) t := by
  simp only [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_I_re, Complex.mul_I_im]
  refine ((hτ.cos.smul hψ).sub (hτ.sin.smul (hψ.mul_const (imQ n)))).congr_deriv ?_
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The derivative of a function of the time** vanishes where the weight does not, if those of the
integrals against all smooth functions do. -/
theorem deriv_eq_zero_of_forall_integral_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {ζ : Y → ℝ}
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) {F : ℝ → Y → H} (hF : IsSmoothFunctionFamily F) {t : ℝ}
    (h : ∀ U : Y → H, ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ U →
      deriv (fun s => ∫ y, ζ y * ⟪U y, F s y⟫ ∂frameVolume e) t = 0) {y : Y} (hy : ζ y ≠ 0) :
    deriv (fun s => F s y) t = 0 := by
  refine eq_of_forall_integral_inner he hζ (hF.deriv.contMDiff t)
    (F' := fun _ => 0) contMDiff_const (fun U hU => ?_) hy
  have hU' : IsSmoothFunctionFamily fun (_ : ℝ) => U := isSmoothFunctionFamily_const hU
  have h1 := (hasDerivAt_integral he ((isSmoothFunctionFamily_const (P := ℝ) hζ).smul
    (hU'.inner hF)) t).deriv
  simp only [smul_eq_mul, h U hU] at h1
  simp only [inner_zero_right, mul_zero, integral_zero]
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact (((innerSL ℝ (U y)).hasFDerivAt.comp_hasDerivAt t
    (hF.differentiableAt y t).hasDerivAt).const_mul (ζ y)).deriv.symm

namespace PhaseAtlas

variable (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **A variation that does not change the integrals** is tangent to the gauge orbit. -/
theorem exists_eq_orbitDirection
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h)
    (h0 : ∀ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v →
      deriv (fun r : ℝ => P.total he u v 1 (x + r • h)) 0 = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ h = orbitDirection he u x f := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  have hA : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (P.phase k h.1) := fun k =>
    (P.isSmoothing_phase k).contMDiff he hh.1
  have hxh : IsSmoothFamily fun r : ℝ => x + r • h := isSmoothFamily_add_smul hx hh
  have ha : IsSmoothFunctionFamily fun r : ℝ => (x + r • h).1 := hxh.1
  have hΦ : IsSmoothFunctionFamily fun r : ℝ => (x + r • h).2 := hxh.2
  have hA' : ∀ k (r : ℝ), P.phase k (x + r • h).1 =
      fun y => P.phase k x.1 y + r * P.phase k h.1 y := fun k r =>
    (P.isSmoothing_phase k).map_add_smul he hx.1 hh.1 r
  -- the derivatives of the three expressions vanish where the weights do not
  have h1 : ∀ k y, P.weight k y ≠ 0 → ∀ i, frameDeriv e i (P.phase k h.1) y = h.1 y i :=
    fun k y hy i => by
    have h2 := deriv_eq_zero_of_forall_integral_inner he (P.contMDiff_weight k)
      (P.isSmoothFunctionFamily_sub_frameDeriv he k ha i) (t := 0) (fun f hf => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_form he u k i hf
        simp only [← hv', h0 v hv]) hy
    have h3 : ∀ r : ℝ, (x + r • h).1 y i - frameDeriv e i (P.phase k (x + r • h).1) y =
        x.1 y i - frameDeriv e i (P.phase k x.1) y +
          r * (h.1 y i - frameDeriv e i (P.phase k h.1) y) := fun r => by
      rw [hA', frameDeriv_add_mul (((P.isSmoothing_phase k).contMDiff he hx.1).mdifferentiableAt
        (by simp)) ((hA k).mdifferentiableAt (by simp))]
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [h3] at h2
    rw [(((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).deriv, one_mul] at h2
    exact (sub_eq_zero.1 h2).symm
  have h2 : ∀ k y, P.weight k y ≠ 0 →
      h.2 y = (-(1 / 2) * P.phase k h.1 y) • spinorSMul (direction he u y) Complex.I (x.2 y) :=
    fun k y hy => by
    have h2 := deriv_eq_zero_of_forall_integral_inner he (P.contMDiff_weight k)
      (P.isSmoothFunctionFamily_spinorSMul he hn k ha hΦ) (t := 0) (fun U hU => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_spinor he u k hU
        simp only [← hv', h0 v hv]) hy
    have h3 := (hasDerivAt_spinorSMul_exp (direction he u y)
      (((hasDerivAt_id' (0 : ℝ)).mul_const (P.phase k h.1 y)).const_add (P.phase k x.1 y)
        |>.div_const 2) (((hasDerivAt_id' (0 : ℝ)).smul_const (h.2 y)).const_add (x.2 y))).deriv
    simp only [factor, hA'] at h2
    have h4 := h3.symm.trans h2
    simp only [zero_mul, add_zero, one_mul, one_smul, zero_smul] at h4
    rw [mul_comm (Complex.exp _), ← spinorSMul_spinorSMul (hn1 y), ← spinorSMul_smul,
      ← spinorSMul_add] at h4
    have h5 := spinorSMul_inv_cancel (hn1 y) (Complex.norm_exp_ofReal_mul_I (P.phase k x.1 y / 2))
      (h.2 y + (P.phase k h.1 y / 2) • spinorSMul (direction he u y) Complex.I (x.2 y))
    rw [h4, spinorSMul, zero_mul] at h5
    rw [eq_neg_of_add_eq_zero_left h5.symm]
    module
  have h3 : ∀ k l y, P.weight k y ≠ 0 → P.weight l y ≠ 0 → P.phase k h.1 y = P.phase l h.1 y :=
    fun k l y hk hl => by
    have h2 := deriv_eq_zero_of_forall_integral_inner he
      ((P.contMDiff_weight k).mul (P.contMDiff_weight l))
      (P.isSmoothFunctionFamily_factor_mul_inv he k l ha) (t := 0) (fun b hb => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_transition he u k l hb
        simp only [Pi.mul_apply, ← hv', h0 v hv]) (mul_ne_zero hk hl)
    simp only [factor_mul_inv, hA'] at h2
    have h3 := ((((((hasDerivAt_id' (0 : ℝ)).mul_const (P.phase k h.1 y)).const_add
      (P.phase k x.1 y)).sub (((hasDerivAt_id' (0 : ℝ)).mul_const (P.phase l h.1 y)).const_add
        (P.phase l x.1 y))).div_const 2).ofReal_comp.mul_const Complex.I).cexp.deriv
    have h4 := ((mul_eq_zero.1 ((mul_eq_zero.1 (h3.symm.trans h2)).resolve_left
      (Complex.exp_ne_zero _))).resolve_right Complex.I_ne_zero)
    rw [Complex.ofReal_eq_zero] at h4
    linarith
  choose κ hκ using P.exists_weight_ne_zero
  have hev : ∀ y, (fun z => -(1 / 2) * P.phase (κ z) h.1 z) =ᶠ[𝓝 y]
      fun z => -(1 / 2) * P.phase (κ y) h.1 z := fun y => by
    filter_upwards [(P.contMDiff_weight (κ y)).continuous.continuousAt.eventually_ne (hκ y)]
      with z hz
    rw [h3 _ _ z (hκ z) hz]
  refine ⟨fun y => -(1 / 2) * P.phase (κ y) h.1 y, fun y => ?_,
    Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => h2 (κ y) y (hκ y))⟩
  · exact (contMDiff_const.mul (hA (κ y))).contMDiffAt.congr_of_eventuallyEq (hev y)
  · have h4 : frameDeriv e i (fun z => -(1 / 2) * P.phase (κ z) h.1 z) y =
        -(1 / 2) * frameDeriv e i (P.phase (κ y) h.1) y := by
      have h5 := frameDeriv_clm_apply e i (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        ((hA (κ y)).mdifferentiableAt (x := y) (by simp))
      rw [frameDeriv, (hev y).mfderiv_eq]
      exact h5
    simp only [orbitDirection, h4, h1 _ y (hκ y)]
    ring

end PhaseAtlas

end FurtherProofs.MonopoleKnot
