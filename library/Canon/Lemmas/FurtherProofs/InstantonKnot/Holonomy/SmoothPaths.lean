/-
Smooth families of paths as smooth maps to the space of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.PathSpace

/-!
# Smooth families of paths

A function of a parameter and the time which is smooth in both is a smooth map from the parameters
to the paths with the integral norm, and its derivatives are bounded by the integrals of the
derivatives of the function.

## Main definition

* `FurtherProofs.InstantonKnot.PathSpace.ofFun`: a function on the line as a path.

## Main results

* `FurtherProofs.InstantonKnot.PathSpace.contDiff_ofFun`: smooth families.
* `FurtherProofs.InstantonKnot.PathSpace.enorm_iteratedFDeriv_ofFun_le`: their derivatives.
-/

open scoped ContDiff Quaternion Topology unitInterval
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.PathSpace

open PropertyP

/-- A continuous function on the unit interval as a path. -/
def ofMap : C(I, ℍ[ℝ]) →L[ℝ] PathSpace :=
  LinearMap.mkContinuous toMap.symm.toLinearMap 1 fun β => by
    rw [one_mul]
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((toMap.symm β).continuous_extend.norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun s _ => norm_toMap_apply_le β s).trans_eq ?_
    simp

theorem extend_ofMap (β : C(I, ℍ[ℝ])) (s : I) : (ofMap β).extend s = β s :=
  congrArg β (projIcc_val zero_le_one s)

open Classical in
/-- The restriction of a continuous function on the line to the unit interval, as a path. -/
def ofFun (f : ℝ → ℍ[ℝ]) : PathSpace :=
  if h : Continuous f then ofMap ⟨fun s => f s, h.comp continuous_subtype_val⟩ else 0

variable {f g : ℝ → ℍ[ℝ]}

theorem ofFun_eq (hf : Continuous f) :
    ofFun f = ofMap ⟨fun s => f s, hf.comp continuous_subtype_val⟩ := dif_pos hf

theorem extend_ofFun (hf : Continuous f) {s : ℝ} (hs : s ∈ I) : (ofFun f).extend s = f s := by
  rw [ofFun_eq hf]
  exact extend_ofMap _ ⟨s, hs⟩

theorem norm_ofFun (hf : Continuous f) : ‖ofFun f‖ = ∫ s in (0 : ℝ)..1, ‖f s‖ :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    exact congrArg norm (extend_ofFun hf hs)

theorem ofFun_add (hf : Continuous f) (hg : Continuous g) :
    ofFun (fun s => f s + g s) = ofFun f + ofFun g := by
  rw [ofFun_eq hf, ofFun_eq hg, ← map_add]
  exact ofFun_eq (hf.add hg)

theorem ofFun_smul (c : ℝ) (hf : Continuous f) : ofFun (fun s => c • f s) = c • ofFun f := by
  rw [ofFun_eq hf, ← map_smul]
  exact ofFun_eq (hf.const_smul c)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : X × ℝ → ℍ[ℝ]}

/-- A smooth family of paths near a parameter, as continuous functions. -/
private theorem exists_ofMap_eq (hb : ContDiff ℝ ∞ b) (m : ℕ) (x : X) :
    ∃ B : X → C(I, ℍ[ℝ]), ContDiffAt ℝ m B x ∧
      (fun x => ofFun fun s => b (x, s)) =ᶠ[𝓝 x] (fun x => ofMap (B x)) ∧
        ∀ s : I, (fun x => B x s) =ᶠ[𝓝 x] fun x => b (x, s) := by
  obtain ⟨B, hB, h⟩ := exists_contDiffAt_path (b := fun x s => b (x, s)) (z₀ := x) m fun s _ =>
    (hb.of_le (mod_cast le_top)).contDiffAt
  refine ⟨B, hB, ?_, fun s => h.mono fun z hz => hz s⟩
  filter_upwards [h] with z hz
  refine (ofFun_eq (hb.continuous.comp (Continuous.prodMk_right z))).trans ?_
  exact congrArg ofMap (ContinuousMap.ext fun s => (hz s).symm)

/-- **A smooth family of paths is a smooth map.** -/
theorem contDiff_ofFun (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => ofFun fun s => b (x, s) :=
  contDiff_infty.2 fun m => contDiff_iff_contDiffAt.2 fun x => by
    obtain ⟨B, hB, h, -⟩ := exists_ofMap_eq hb m x
    exact (ofMap.contDiff.contDiffAt.comp x hB).congr_of_eventuallyEq h

/-- **The derivatives of a smooth family of paths** are bounded by integrals. -/
theorem enorm_iteratedFDeriv_ofFun_le (hb : ContDiff ℝ ∞ b) (m : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ m (fun x => ofFun fun s => b (x, s)) x‖ₑ ≤
      ∫⁻ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ m (fun x => b (x, s)) x‖ₑ := by
  obtain ⟨B, hB, h, hs⟩ := exists_ofMap_eq hb m x
  rw [(h.iteratedFDeriv ℝ m).self_of_nhds]
  have h1 (v : Fin m → X) : ‖iteratedFDeriv ℝ m (fun x => ofMap (B x)) x v‖ₑ ≤
      (∫⁻ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ m (fun x => b (x, s)) x‖ₑ) * ∏ i, ‖v i‖ₑ := by
    have h2 : iteratedFDeriv ℝ m (fun x => ofMap (B x)) x v = ofMap (iteratedFDeriv ℝ m B x v) :=
      congrArg (fun L => L v) (ofMap.iteratedFDeriv_comp_left hB le_rfl)
    rw [h2, ← ofReal_norm, norm_def, pathSize, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_norm_eq_lintegral_enorm
        ((ofMap _).continuous_extend.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      ← lintegral_mul_const' _ _ (ENNReal.prod_lt_top fun _ _ => enorm_lt_top).ne]
    refine (lintegral_mono_set Ioc_subset_Icc_self).trans
      (setLIntegral_mono' measurableSet_Icc fun s hsI => ?_)
    have h3 : iteratedFDeriv ℝ m (fun x => B x ⟨s, hsI⟩) x v =
        (iteratedFDeriv ℝ m B x v) ⟨s, hsI⟩ := congrArg (fun L => L v)
      ((ContinuousMap.evalCLM ℝ (⟨s, hsI⟩ : I)).iteratedFDeriv_comp_left hB le_rfl)
    rw [show (ofMap (iteratedFDeriv ℝ m B x v)).extend s = _ from extend_ofMap _ ⟨s, hsI⟩, ← h3,
      ((hs ⟨s, hsI⟩).iteratedFDeriv ℝ m).self_of_nhds]
    exact (ENNReal.coe_le_coe.2 (ContinuousMultilinearMap.le_opNNNorm _ v)).trans_eq
      ((ENNReal.coe_mul _ _).trans (congrArg _ (ENNReal.ofNNReal_finsetProd _ _)))
  generalize ∫⁻ s in Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ m (fun x => b (x, s)) x‖ₑ = R at h1 ⊢
  induction R with
  | top => exact le_top
  | coe R =>
    refine enorm_le_coe.2 (ContinuousMultilinearMap.opNNNorm_le_iff.2 fun v => ?_)
    refine ENNReal.coe_le_coe.1 ((h1 v).trans_eq ?_)
    exact ((ENNReal.coe_mul _ _).trans (congrArg _ (ENNReal.ofNNReal_finsetProd _ _))).symm

/-- **The derivative of a smooth family of paths.** -/
theorem hasDerivAt_ofFun {b : ℝ × ℝ → ℍ[ℝ]} (hb : ContDiff ℝ ∞ b) (r : ℝ) :
    HasDerivAt (fun r => ofFun fun s => b (r, s))
      (ofFun fun s => deriv (fun r => b (r, s)) r) r := by
  obtain ⟨B, hB, h, hs⟩ := exists_ofMap_eq hb 1 r
  have h1 := (hB.differentiableAt one_ne_zero).hasDerivAt
  refine (ofMap.hasFDerivAt.comp_hasDerivAt r h1).congr_of_eventuallyEq h |>.congr_deriv ?_
  have h2 : Continuous fun s => deriv (fun r => b (r, s)) r := by
    have h3 (s : ℝ) : deriv (fun r => b (r, s)) r = fderiv ℝ b (r, s) (1, 0) :=
      ((hb.differentiable (by simp) (r, s)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r s))).deriv
    simp only [h3]
    exact ((hb.continuous_fderiv (by simp)).comp (Continuous.prodMk_right r)).clm_apply
      continuous_const
  rw [ofFun_eq h2]
  refine congrArg ofMap (ContinuousMap.ext fun s => ?_)
  have h3 : HasDerivAt (fun r => B r s) (deriv B r s) r :=
    (ContinuousMap.evalCLM ℝ s : C(I, ℍ[ℝ]) →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt r h1
  exact h3.deriv.symm.trans (hs s).deriv_eq

/-- A transport with the time multiplied by a constant. -/
theorem transport_comp_mul {f : ℝ → ℍ[ℝ]} (hf : IsImaginaryPath f) (t s : ℝ) :
    PropertyP.transport (fun s => t • f (t * s)) s = PropertyP.transport f (t * s) := by
  have h1 : IsImaginaryPath fun s => t • f (t * s) :=
    ⟨(hf.continuous.comp (continuous_const_mul t)).const_smul t, fun s => by
      rw [Quaternion.re_smul, hf.re, smul_zero]⟩
  have h2 := h1.eq_transport_mul (u := fun s => PropertyP.transport f (t * s)) (fun s => by
    have h3 := (hasDerivAt_transport hf.continuous (t * s)).scomp s
      ((hasDerivAt_id s).const_mul t)
    refine h3.congr_deriv ?_
    rw [mul_one, smul_neg, smul_mul_assoc]) s
  rw [mul_zero, PropertyP.transport_zero hf.continuous, mul_one] at h2
  exact h2.symm

end FurtherProofs.InstantonKnot.PathSpace
