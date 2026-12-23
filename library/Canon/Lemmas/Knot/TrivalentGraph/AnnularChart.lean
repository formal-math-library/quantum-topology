/-
A chart of a thickened annulus in three-space.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A chart of a thickened annulus

The space `(ℝ × AddCircle 3) × ℝ`, a thickened open annulus, embeds as an open subset of
`(ℝ × ℝ) × ℝ`: polar coordinates with radius `exp r`.

## Main results

* `Knot.KTG.polarHomeomorph`: the homeomorphism `(r, ζ) ↦ exp r * ζ` from `ℝ × Circle` onto the
  nonzero complex numbers.
* `Knot.KTG.exists_isOpenEmbedding_annulus`: an open embedding of `(ℝ × AddCircle 3) × ℝ` into
  `(ℝ × ℝ) × ℝ` exists, which lifts to the smooth immersion `Knot.KTG.annulusLift`.
-/

open Set Topology
open scoped ContDiff

namespace Knot.KTG

/-- The point `w / ‖w‖` of the unit circle, for a nonzero complex number `w`. -/
noncomputable def circleDirection (w : {w : ℂ // w ≠ 0}) : Circle where
  val := (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 w.2)]

/-- The direction of a nonzero complex number is `w / ‖w‖`. -/
theorem coe_circleDirection (w : {w : ℂ // w ≠ 0}) :
    (circleDirection w : ℂ) = (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ) :=
  rfl

/-- The direction `w / ‖w‖` depends continuously on the nonzero complex number `w`. -/
theorem continuous_circleDirection : Continuous circleDirection := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.div
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
    fun w => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)

/-- Polar coordinates with radius `exp r`: the homeomorphism `(r, ζ) ↦ exp r * ζ` from
`ℝ × Circle` onto the nonzero complex numbers, with inverse `w ↦ (log ‖w‖, w / ‖w‖)`. -/
noncomputable def polarHomeomorph : ℝ × Circle ≃ₜ {w : ℂ // w ≠ 0} where
  toFun p := ⟨((Real.exp p.1 : ℝ) : ℂ) * (p.2 : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos p.1).ne') p.2.coe_ne_zero⟩
  invFun w := (Real.log ‖(w : ℂ)‖, circleDirection w)
  left_inv := by
    rintro ⟨r, ζ⟩
    have hn : ‖((Real.exp r : ℝ) : ℂ) * (ζ : ℂ)‖ = Real.exp r := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos r)]
    refine Prod.ext ?_ (Circle.ext ?_)
    · change Real.log ‖((Real.exp r : ℝ) : ℂ) * (ζ : ℂ)‖ = r
      rw [hn, Real.log_exp]
    · change ((Real.exp r : ℝ) : ℂ) * (ζ : ℂ) / ((‖((Real.exp r : ℝ) : ℂ) * (ζ : ℂ)‖ : ℝ) : ℂ) =
        (ζ : ℂ)
      rw [hn, mul_div_assoc, mul_div_left_comm,
        div_self (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'), mul_one]
  right_inv := by
    rintro ⟨w, hw⟩
    refine Subtype.ext ?_
    change ((Real.exp (Real.log ‖w‖) : ℝ) : ℂ) * (w / ((‖w‖ : ℝ) : ℂ)) = w
    rw [Real.exp_log (norm_pos_iff.2 hw),
      mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    ((continuous_norm.comp continuous_subtype_val).log fun w => norm_ne_zero_iff.2 w.2).prodMk
      continuous_circleDirection

/-- Polar coordinates `(r, ζ) ↦ exp r * ζ` are an open embedding of `ℝ × Circle` into `ℂ`. -/
theorem isOpenEmbedding_polar :
    IsOpenEmbedding fun p : ℝ × Circle => ((Real.exp p.1 : ℝ) : ℂ) * (p.2 : ℂ) :=
  (isOpen_ne.isOpenEmbedding_subtypeVal).comp polarHomeomorph.isOpenEmbedding

/-- The turns of `(r, θ)` as a complex logarithm: `r + (2πθ / 3) i`. -/
noncomputable def annulusLog : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((2 * Real.pi / 3 : ℝ) • Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- Polar coordinates on the universal cover of the thickened annulus. -/
noncomputable def annulusLift (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (Complex.equivRealProdCLM (Complex.exp (annulusLog p.1)), p.2)

/-- The value of `annulusLog`. -/
theorem annulusLog_apply (q : ℝ × ℝ) :
    annulusLog q = (q.1 : ℂ) + ((2 * Real.pi / 3 * q.2 : ℝ) : ℂ) * Complex.I := by
  simp [annulusLog]
  ring

/-- Polar coordinates on the cover are smooth. -/
theorem contDiff_annulusLift : ContDiff ℝ ∞ annulusLift :=
  (Complex.equivRealProdCLM.contDiff.comp
    (Complex.contDiff_exp.comp (annulusLog.contDiff.comp contDiff_fst))).prodMk contDiff_snd

/-- Polar coordinates on the cover are an immersion. -/
theorem injective_fderiv_annulusLift (p : (ℝ × ℝ) × ℝ) :
    Function.Injective (fderiv ℝ annulusLift p) := by
  have h1 := Complex.equivRealProdCLM.hasFDerivAt.comp p.1
    (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp p.1 annulusLog.hasFDerivAt)
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ =>
      ((Complex.equivRealProdCLM ∘ Complex.exp ∘ annulusLog) q.1, q.2)) _ p :=
    (h1.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show annulusLift = fun q : (ℝ × ℝ) × ℝ =>
    ((Complex.equivRealProdCLM ∘ Complex.exp ∘ annulusLog) q.1, q.2) from rfl, h2.fderiv]
  rintro ⟨a, c⟩ ⟨a', c'⟩ e
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk.injEq,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    EmbeddingLike.apply_eq_iff_eq, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at e
  have h3 := mul_right_cancel₀ (Complex.exp_ne_zero _) e.1
  rw [annulusLog_apply, annulusLog_apply] at h3
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp [Real.pi_ne_zero] at hre him
  exact Prod.ext (Prod.ext hre him) e.2

/-- The thickened annulus `(ℝ × AddCircle 3) × ℝ` has an open embedding into `(ℝ × ℝ) × ℝ`, polar
coordinates, which lifts to `annulusLift`. -/
theorem exists_isOpenEmbedding_annulus :
    ∃ f : (ℝ × AddCircle (3 : ℝ)) × ℝ → (ℝ × ℝ) × ℝ, IsOpenEmbedding f ∧
      ∀ x θ z : ℝ, f ((x, (θ : AddCircle (3 : ℝ))), z) = annulusLift ((x, θ), z) := by
  refine ⟨_, ((Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_polar.comp ((Homeomorph.refl ℝ).prodCongr
      (AddCircle.homeomorphCircle (by norm_num : (3 : ℝ) ≠ 0))).isOpenEmbedding)).prodMap
    IsOpenEmbedding.id), fun x θ z => ?_⟩
  show ((Complex.equivRealProdCLM (((Real.exp x : ℝ) : ℂ) *
    (AddCircle.homeomorphCircle (by norm_num : (3 : ℝ) ≠ 0) (θ : AddCircle (3 : ℝ)) : ℂ))), z) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, annulusLift,
    annulusLog_apply, Circle.coe_exp, Complex.exp_add, Complex.ofReal_exp]

end Knot.KTG
