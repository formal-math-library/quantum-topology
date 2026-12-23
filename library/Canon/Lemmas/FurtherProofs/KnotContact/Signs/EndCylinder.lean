/-
The end of an operator as a linear problem with one puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds

/-!
# Cylinders over ends

The end of an operator of a cap beyond a radius `R` is invariant under scaling. Continued to the
whole upper half plane it is the *cylinder* over the end: a linear problem with the single puncture
zero, whose ends at zero and at infinity are both the end of the operator, without further unknowns.

The frame of the end gives a frame of the cylinder in which the term of order zero is that of the
end. So the cylinder has index zero, and no section lies in its kernel: it is framed by the empty
list of equations. A problem whose punctures lie close together, seen from far off, is near the
cylinder over its end at infinity.

## Main definitions

* `KnotContact.EndOperator.cylinder`: the cylinder over the end of an operator

## Main results

* `KnotContact.EndOperator.IsStatic.hasEnds_cylinder`: its ends
* `KnotContact.EndOperator.IsCap.hasIndex_cylinder`: its index is zero
* `KnotContact.EndOperator.IsCap.isFramedBy_cylinder`: it is framed by no equations
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open Compactness (stripEnd)

/-- The term of order zero in a frame, in the coordinate of the strip. -/
theorem map_conj_smul_gaugePotential {Φ : ℂ → Vec →L[ℂ] Vec} (B : ℂ → Vec →L[ℝ] Vec) {w : ℂ}
    (hw : w ∈ endStrip) (hb : Function.Bijective (Φ (Complex.exp w)))
    (hd : DifferentiableWithinAt ℝ (fun w => Φ (Complex.exp w)) endStrip w) (ξ : Vec) :
    Φ (Complex.exp w) ((conj (Complex.exp w) • gaugePotential Φ B (Complex.exp w)) ξ) =
      fderivWithin ℝ (fun w => Φ (Complex.exp w)) endStrip w 1 ξ +
        Complex.I • fderivWithin ℝ (fun w => Φ (Complex.exp w)) endStrip w Complex.I ξ +
          (conj (Complex.exp w) • B (Complex.exp w)) (Φ (Complex.exp w) ξ) := by
  have hd' : DifferentiableWithinAt ℝ Φ upperHalf (Complex.exp w) := by
    have := differentiableWithinAt_of_comp_exp (u := Φ) (x := 0) hw (by simpa using hd)
    simpa using this
  have hz : Complex.exp w ∈ upperHalf := by simpa using add_exp_mem hw 0
  have hu := uniqueDiffOn_upperHalf _ hz
  have hu' := uniqueDiffOn_endStrip w hw
  let A : (Vec →L[ℂ] Vec) →L[ℝ] Vec := (ContinuousLinearMap.apply ℂ Vec ξ).restrictScalars ℝ
  have h1 := ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).hasFDerivAt
    |>.comp_hasFDerivWithinAt _ hd'.hasFDerivWithinAt).fderivWithin hu
  have h2 := (A.hasFDerivAt.comp_hasFDerivWithinAt _ hd'.hasFDerivWithinAt).fderivWithin hu
  have h3 := A.hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt
  have h4 := fderivWithin_endPoint (x := (Fin.elim0 : Fin 0 → ℝ)) (e := none) (v := fun z => Φ z ξ)
    hw (by
      rw [endPoint_none]
      exact h3.differentiableWithinAt)
  rw [endPoint_none] at h4
  have h5 (c : ℂ) : fderivWithin ℝ (fun w => Φ (Complex.exp w)) endStrip w c ξ =
      fderivWithin ℝ (fun w => Φ (Complex.exp w) ξ) endStrip w c :=
    (DFunLike.congr_fun (h3.fderivWithin hu') c).symm
  have h6 (c : ℂ) :
      fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf (Complex.exp w) c ξ =
        fderivWithin ℝ (fun z => Φ z ξ) upperHalf (Complex.exp w) c :=
    (DFunLike.congr_fun (DFunLike.congr_fun h1 c) ξ).trans (DFunLike.congr_fun h2 c).symm
  have h7 : Φ (Complex.exp w) (gaugePotential Φ B (Complex.exp w) ξ) =
      fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf (Complex.exp w) 1 ξ +
        Complex.I • fderivWithin ℝ (fun z => (Φ z).restrictScalars ℝ) upperHalf (Complex.exp w)
          Complex.I ξ + B (Complex.exp w) (Φ (Complex.exp w) ξ) :=
    (isInvertible_of_bijective hb).self_apply_inverse _
  rw [h5, h5, h4, smul_apply, map_smul, h7, h6, h6, smul_add]
  rfl

namespace EndOperator

/-- The end of the operator beyond the radius `R`, as a problem with the puncture zero that is
invariant under scaling. -/
abbrev cylinder (C : EndOperator) (R : ℝ) (r : Vec) : DiscProblem where
  arity := 1
  puncture _ := 0
  frame s := C.frame (if 0 ≤ s then R else -R)
  potential z := (R / ‖z‖) • C.potential ((R / ‖z‖ : ℝ) * z)
  radial := r
  unknowns := 0
  image := Fin.elim0

variable {C : EndOperator} {R : ℝ} {r : Vec}

theorem puncturedHalf_zero : puncturedHalf (fun _ : Fin 1 => (0 : ℝ)) = upperHalf \ {0} := by
  ext z
  simp [puncturedHalf, upperHalf]

/-- The term of order zero in the coordinate of the strip. -/
theorem conj_smul_potential_cylinder (w : ℂ) :
    conj (Complex.exp w) • (C.cylinder R r).potential (Complex.exp w) =
      conj (R * Complex.exp (w.im * Complex.I)) •
        C.potential (R * Complex.exp (w.im * Complex.I)) := by
  have h0 := Real.exp_pos w.re
  have h1 : Complex.exp w = Real.exp w.re * Complex.exp (w.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h2 : ((R / Real.exp w.re : ℝ) : ℂ) * Complex.exp w =
      R * Complex.exp (w.im * Complex.I) := by
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0.ne']
  change conj (Complex.exp w) • (R / ‖Complex.exp w‖) •
    C.potential ((R / ‖Complex.exp w‖ : ℝ) * Complex.exp w) = _
  rw [Complex.norm_exp, h2, ← h2, map_mul, Complex.conj_ofReal, mul_comm _ (conj _), mul_smul, h2]
  exact congrArg _ (ContinuousLinearMap.ext fun v => (Complex.coe_smul _ _).symm)

/-- Beyond the radius `R` the cylinder is the operator. -/
theorem IsStatic.potential_cylinder (h : C.IsStatic R) {z : ℂ} (hz : z ∈ upperHalf)
    (hR : R ≤ ‖z‖) : (C.cylinder R r).potential z = C.potential z := by
  have h0 := h.1.trans_le hR
  have h1 := h.smul_potential_eq (h.mono hR) (u := (‖z‖ : ℂ)⁻¹ * z) ?_ ?_
  · rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 h0.ne')] at h1
    change (R / ‖z‖) • C.potential ((R / ‖z‖ : ℝ) * z) = _
    rw [Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm R, mul_smul, mul_assoc, ← h1,
      inv_smul_smul₀ h0.ne']
  · rw [← Complex.ofReal_inv]
    show 0 ≤ (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 h0.le) hz
  · rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0.ne']

theorem IsStatic.frame_cylinder (h : C.IsStatic R) {s : ℝ} (hs : R ≤ |s|) :
    (C.cylinder R r).frame s = C.frame s := by
  have h0 := h.1
  change C.frame (if 0 ≤ s then R else -R) = _
  split_ifs with h1
  · rw [abs_of_nonneg h1] at hs
    exact (h.2.1 s hs).symm
  · rw [abs_of_neg (not_le.1 h1)] at hs
    exact (h.2.2.1 s (by linarith)).symm

section Gauge

variable {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin 0) → ℝ → Vec →L[ℝ] Vec} {G : ℝ → Vec →L[ℂ] Vec}

/-- The limit of a frame at the end of the operator gives the term there. -/
theorem IsStatic.map_term (h : C.IsStatic R) (hΦ : (C.toProblem.problem r).IsGaugedBy Φ T)
    (hG : ContDiffOn ℝ ∞ G (Icc 0 Real.pi))
    (hd : IsExpDecaying 1 fun w => Φ (Complex.exp w) - G w.im) {w : ℂ} (hw : w ∈ endStrip)
    (ξ : Vec) : G w.im (T none w.im ξ) =
      fderivWithin ℝ (fun w => G w.im) endStrip w 1 ξ +
        Complex.I • fderivWithin ℝ (fun w => G w.im) endStrip w Complex.I ξ +
          (conj (Complex.exp w) • (C.cylinder R r).potential (Complex.exp w)) (G w.im ξ) := by
  have hv (t : ℝ) : (t + w.im * Complex.I : ℂ) ∈ endStrip := by simpa [endStrip] using hw
  have hG' {u : ℂ} (hu : u.im = w.im) : HasFDerivWithinAt (fun w => G w.im)
      (Complex.imCLM.smulRight (derivWithin G (Icc 0 Real.pi) w.im)) endStrip u := by
    have h1 := (hG.differentiableOn (by simp) w.im hw).hasDerivWithinAt
    rw [← hu] at h1 ⊢
    exact h1.hasFDerivWithinAt.comp u Complex.imCLM.hasFDerivWithinAt fun w hw => hw
  have hl : Tendsto (fun t : ℝ => (t + w.im * Complex.I : ℂ)) atTop (stripEnd 1) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall hv)⟩
    exact tendsto_id.congr fun t => by simp
  obtain ⟨h1, h2⟩ := hd.tendsto
  have hA : Tendsto (fun t : ℝ => Φ (Complex.exp (t + w.im * Complex.I))) atTop (𝓝 (G w.im)) := by
    simpa using (h1.comp hl).add_const (G w.im)
  have happ {x : ℝ → Vec} {x₀ : Vec} (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto
      (fun t : ℝ => Φ (Complex.exp (t + w.im * Complex.I)) (x t)) atTop (𝓝 (G w.im x₀)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec) (F := Vec)).continuous.tendsto _).comp
      (hA.prodMk_nhds hx)
  have hB : Tendsto (fun t : ℝ => (conj (Complex.exp (t + w.im * Complex.I)) •
      gaugePotential Φ C.potential (Complex.exp (t + w.im * Complex.I))) ξ) atTop
        (𝓝 (T none w.im ξ)) := by
    have h3 := (hΦ.term_top.tendsto.1.comp hl).add_const (T none w.im)
    rw [zero_add] at h3
    refine (((ContinuousLinearMap.apply ℝ Vec ξ).continuous.tendsto _).comp h3).congr fun t => ?_
    simp [EndOperator.toProblem, EndProblem.problem]
  have hD (c : ℂ) : Tendsto (fun t : ℝ => fderivWithin ℝ (fun w => Φ (Complex.exp w) - G w.im)
      endStrip (t + w.im * Complex.I) c ξ + fderivWithin ℝ (fun w => G w.im) endStrip w c ξ) atTop
        (𝓝 (fderivWithin ℝ (fun w => G w.im) endStrip w c ξ)) := by
    have h3 := (((ContinuousLinearMap.apply ℂ Vec ξ).continuous.comp
      (ContinuousLinearMap.apply ℝ _ c).continuous).tendsto _).comp (h2.comp hl)
    simpa using h3.add_const (fderivWithin ℝ (fun w => G w.im) endStrip w c ξ)
  refine tendsto_nhds_unique (happ hB) ((((hD 1).add ((hD Complex.I).const_smul Complex.I)).add
    (((conj (Complex.exp w) • (C.cylinder R r).potential (Complex.exp w)).continuous.tendsto _).comp
      (happ (tendsto_const_nhds (x := ξ))))).congr' ?_)
  filter_upwards [eventually_ge_atTop R] with t ht
  have hz {u : ℂ} (hu : u ∈ endStrip) : Complex.exp u ∈ upperHalf := by
    simpa using add_exp_mem hu 0
  have h3 : DifferentiableWithinAt ℝ (fun w => Φ (Complex.exp w)) endStrip
      (t + w.im * Complex.I) :=
    (hΦ.contDiffOn.differentiableOn (by simp) _ ⟨hz (hv t), fun i => i.elim0⟩).comp
      (t := puncturedHalf Fin.elim0) _ ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars
        ℝ).differentiableAt.differentiableWithinAt fun u hu => ⟨hz hu, fun i => i.elim0⟩
  have h4 : fderivWithin ℝ (fun w => Φ (Complex.exp w) - G w.im) endStrip (t + w.im * Complex.I) =
      fderivWithin ℝ (fun w => Φ (Complex.exp w)) endStrip (t + w.im * Complex.I) -
        fderivWithin ℝ (fun w => G w.im) endStrip w := by
    rw [fderivWithin_fun_sub (uniqueDiffOn_endStrip _ (hv t)) h3
      (hG' (by simp)).differentiableWithinAt, (hG' (by simp)).fderivWithin
        (uniqueDiffOn_endStrip _ (hv t)), (hG' rfl).fderivWithin (uniqueDiffOn_endStrip _ hw)]
  have h5 : (C.cylinder R r).potential (Complex.exp (t + w.im * Complex.I)) =
      C.potential (Complex.exp (t + w.im * Complex.I)) := h.potential_cylinder (hz (hv t)) (by
    rw [Complex.norm_exp]
    simpa using ht.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)))
  have h6 := conj_smul_potential_cylinder (C := C) (R := R) (r := r) (t + w.im * Complex.I)
  rw [h5] at h6
  rw [map_conj_smul_gaugePotential C.potential (hv t) (hΦ.bijective _ ⟨hz (hv t),
    fun i => i.elim0⟩) h3 ξ, h6, h4, conj_smul_potential_cylinder (r := r)]
  simp

/-- The term of the cylinder in the limit of the frame. -/
theorem IsStatic.conj_smul_gaugePotential (h : C.IsStatic R)
    (hΦ : (C.toProblem.problem r).IsGaugedBy Φ T) (hG : ContDiffOn ℝ ∞ G (Icc 0 Real.pi))
    (hGb : ∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ))
    (hd : IsExpDecaying 1 fun w => Φ (Complex.exp w) - G w.im) {w : ℂ} (hw : w ∈ endStrip) :
    conj (Complex.exp w) • gaugePotential (fun z => G z.arg) (C.cylinder R r).potential
      (Complex.exp w) = T none w.im := by
  have h1 : EqOn (fun w => G (Complex.exp w).arg) (fun w => G w.im) endStrip := fun u hu =>
    congrArg G (arg_exp_of_mem hu)
  have h2 : DifferentiableWithinAt ℝ (fun w => G w.im) endStrip w :=
    (hG.differentiableOn (by simp) _ hw).comp w
      Complex.imCLM.differentiableAt.differentiableWithinAt fun w hw => hw
  refine ContinuousLinearMap.ext fun ξ => (hGb _ hw).1 ?_
  have h3 := map_conj_smul_gaugePotential (Φ := fun z => G z.arg) (C.cylinder R r).potential hw
    (by simpa only [arg_exp_of_mem hw] using hGb _ hw) (h2.congr h1 (h1 hw)) ξ
  rw [fderivWithin_congr h1 (h1 hw)] at h3
  simp only [arg_exp_of_mem hw] at h3
  rw [h3, h.map_term hΦ hG hd hw]

/-- The boundary condition of the cylinder in the limit of the frame. -/
theorem IsStatic.range_frame (h : C.IsStatic R) (hΦ : (C.toProblem.problem r).IsGaugedBy Φ T)
    (hGb : ∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ))
    (hd : IsExpDecaying 1 fun w => Φ (Complex.exp w) - G w.im) {s : ℝ} (hs : s ≠ 0) :
    range ((C.cylinder R r).frame s) = G (s : ℂ).arg '' CR.realSubspace 3 := by
  have hθ : (s : ℂ).arg ∈ Icc 0 Real.pi :=
    ⟨Complex.arg_nonneg_iff.2 (by simp), Complex.arg_le_pi _⟩
  have hA : Tendsto (fun t : ℝ => Φ (t * s : ℝ)) atTop (𝓝 (G (s : ℂ).arg)) := by
    have h1 : Tendsto (fun t : ℝ => ((t * s : ℝ) : ℂ)) atTop
        (Bornology.cobounded ℂ ⊓ 𝓟 upperHalf) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun t => by simp [upperHalf])⟩
      rw [← comap_norm_atTop, tendsto_comap_iff]
      exact (tendsto_abs_atTop_atTop.atTop_mul_const (abs_pos.2 hs)).congr fun t => by simp
    have h2 := (hd.tendsto.1.comp (Compactness.tendsto_log_infinity.comp h1)).add_const
      (G (s : ℂ).arg)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h3 : ((t * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero ht.ne' hs)
    have h4 : ((t * s : ℝ) : ℂ).arg = (s : ℂ).arg := by
      rw [Complex.ofReal_mul, Complex.arg_real_mul _ ht]
    simp only [Function.comp_apply]
    rw [Complex.exp_log h3, Complex.log_im, h4, sub_add_cancel]
  have hfar : ∀ᶠ t in atTop, range ((C.cylinder R r).frame s) =
      Φ (t * s : ℝ) '' CR.realSubspace 3 := by
    filter_upwards [eventually_ge_atTop (R / |s|), eventually_gt_atTop 0] with t ht ht0
    have h1 : R ≤ |t * s| := by
      rw [abs_mul, abs_of_pos ht0]
      exact (div_le_iff₀ (abs_pos.2 hs)).1 ht
    rw [← hΦ.range_frame (t * s) fun i => i.elim0]
    refine congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] Vec => range A) (Eq.trans ?_
      (h.frame_cylinder (r := r) h1))
    change C.frame _ = C.frame _
    simp only [mul_nonneg_iff_of_pos_left ht0]
  let V : Submodule ℝ Vec := LinearMap.range ((C.cylinder R r).frame s).toLinearMap
  let M (A : Vec →L[ℂ] Vec) : Submodule ℝ Vec :=
    (CR.realSubspace 3).map (A.restrictScalars ℝ).toLinearMap
  obtain ⟨t, ht⟩ := hfar.exists
  have h1 : V = M (Φ (t * s : ℝ)) := SetLike.coe_injective ht
  have hle : M (G (s : ℂ).arg) ≤ V := by
    rintro _ ⟨v, hv, rfl⟩
    have h2 := ((ContinuousLinearMap.apply ℂ Vec v).continuous.tendsto _).comp hA
    refine V.closed_of_finiteDimensional.mem_of_tendsto h2 ?_
    filter_upwards [hfar] with t ht
    exact ht.superset ⟨v, hv, rfl⟩
  have hfin {A : Vec →L[ℂ] Vec} (hA : Function.Injective A) :
      Module.finrank ℝ (M A) = Module.finrank ℝ (CR.realSubspace 3) :=
    (Submodule.equivMapOfInjective (A.restrictScalars ℝ).toLinearMap hA _).finrank_eq.symm
  have h2 := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [h1, hfin (hGb _ hθ).1, hfin (hΦ.bijective _ ⟨by simp, fun i => i.elim0⟩).1])
  exact congrArg (fun W : Submodule ℝ Vec => (W : Set Vec)) h2.symm

theorem contDiffOn_potential_cylinder (hR : 0 < R) (hC : ContDiffOn ℝ ∞ C.potential upperHalf) :
    ContDiffOn ℝ ∞ (C.cylinder R r).potential (puncturedHalf (C.cylinder R r).puncture) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => R / ‖z‖) (puncturedHalf (C.cylinder R r).puncture) :=
    contDiffOn_const.div (fun z hz => (contDiffAt_norm ℝ fun h => hz.2 0 (by simpa using h))
      |>.contDiffWithinAt) fun z hz h => hz.2 0 (by simpa using h)
  refine h1.smul (hC.comp ((Complex.ofRealCLM.contDiff.comp_contDiffOn h1).mul contDiffOn_id)
    fun z hz => ?_)
  show 0 ≤ (((R / ‖z‖ : ℝ) : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_nonneg (div_nonneg hR.le (norm_nonneg z)) hz.1

/-- The limit of the frame is a change of frame for the cylinder. -/
theorem IsStatic.isGaugedBy_cylinder (h : C.IsStatic R)
    (hΦ : (C.toProblem.problem r).IsGaugedBy Φ T) (hG : ContDiffOn ℝ ∞ G (Icc 0 Real.pi))
    (hGb : ∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ))
    (hd : IsExpDecaying 1 fun w => Φ (Complex.exp w) - G w.im) :
    (C.cylinder R r).IsGaugedBy (fun z => G z.arg) fun _ => T none := by
  have hlim (σ : ℝ) : IsExpDecaying σ fun w => G (Complex.exp w).arg - G w.im :=
    (isExpDecaying_zero σ).congr (R := 0) fun w hw _ => by rw [arg_exp_of_mem hw, sub_self]
  have hterm (σ : ℝ) : IsExpDecaying σ fun w => conj (Complex.exp w) • gaugePotential
      (fun z => G z.arg) (C.cylinder R r).potential (Complex.exp w) - T none w.im :=
    (isExpDecaying_zero σ).congr (R := 0) fun w hw _ => by
      rw [h.conj_smul_gaugePotential hΦ hG hGb hd hw, sub_self]
  have harg {z : ℂ} (hz : z ∈ upperHalf) : z.arg ∈ Icc 0 Real.pi :=
    ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
  refine {
    injective_puncture := Function.injective_of_subsingleton _
    contDiffOn_potential := contDiffOn_potential_cylinder h.1
      (puncturedHalf_elim0 ▸ hΦ.contDiffOn_potential)
    contDiffOn := hG.comp (contDiffOn_arg.mono puncturedHalf_zero.subset) fun z hz => harg hz.1
    bijective := fun z hz => hGb _ (harg hz.1)
    range_frame := fun s hs => h.range_frame hΦ hGb hd (hs 0)
    contDiffOn_term := fun _ => hΦ.contDiffOn_term none
    limit := fun _ => ⟨G, hG, hGb, (hlim _).congr (R := 0) fun w _ _ => by simp⟩
    limit_top := ⟨G, hG, hGb, hlim 1⟩
    term := fun _ => (hterm _).congr (R := 0) fun w _ _ => by simp
    term_top := hterm 1 }

end Gauge

/-- **The ends of the cylinder** are that of the operator. -/
theorem IsStatic.hasEnds_cylinder (h : C.IsStatic R)
    (hC : ∀ s, LinearIndependent ℂ fun i => C.frame s (Pi.single i 1)) :
    (C.cylinder R r).HasEnds C fun _ => C := by
  have hend (σ : ℝ) : (C.cylinder R r).HasEnd 0 σ C := by
    refine ⟨R, h, ?_, ?_, ?_⟩
    · refine (isExpDecaying_zero σ).congr (R := 0) fun w _ _ => sub_eq_zero.2 (congrArg C.frame ?_)
      rw [if_pos (by simpa using (Real.exp_pos _).le)]
    · refine (isExpDecaying_zero σ).congr (R := 0) fun w _ _ => sub_eq_zero.2 (congrArg C.frame ?_)
      rw [if_neg (by simpa using Real.exp_pos _)]
    · refine (isExpDecaying_zero σ).congr (R := 0) fun w _ _ => sub_eq_zero.2 ?_
      rw [Complex.ofReal_zero, zero_add]
      exact conj_smul_potential_cylinder (r := r) w
  refine ⟨fun s hs => ?_, fun s _ => hC _, hend 1, fun _ => hend (-1), 1, one_pos,
    fun j => j.elim0⟩
  have h1 : ∀ᶠ x in 𝓝 s, (0 ≤ x ↔ 0 ≤ s) := by
    rcases (show s ≠ 0 from hs 0).lt_or_gt with h0 | h0
    · filter_upwards [eventually_lt_nhds h0] with x hx using
        iff_of_false (not_le.2 hx) (not_le.2 h0)
    · filter_upwards [eventually_gt_nhds h0] with x hx using iff_of_true hx.le h0.le
  refine (contDiffAt_const (c := C.frame (if 0 ≤ s then R else -R))).congr_of_eventuallyEq
    ?_ |>.contDiffWithinAt
  filter_upwards [h1] with x hx using congrArg C.frame (if_congr hx rfl rfl)

/-- The cylinder is gauged by one slow end. -/
theorem IsCap.exists_isGaugedBy_cylinder (h : C.IsCap r) (hR : C.IsStatic R) :
    ∃ (Φ : ℂ → Vec →L[ℂ] Vec) (T : ℝ → Vec →L[ℝ] Vec) (n : ℤ),
      (C.cylinder R r).IsGaugedBy Φ (fun _ => T) ∧ IsSlowEnd T n ∧ ∀ z ∈ upperHalf \ {0},
        gaugePotential Φ (C.cylinder R r).potential z = ScaledHalfPlane.endTerm T z := by
  obtain ⟨-, -, Φ, T, n, hΦ, hT, -⟩ := h.hasIndex
  obtain ⟨G, hG, hGb, hd⟩ := hΦ.limit_top
  refine ⟨_, _, n none, hR.isGaugedBy_cylinder hΦ hG hGb hd, hT none, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ endStrip, Complex.exp w = z :=
    ⟨Complex.log z, by
      constructor <;> rw [Complex.log_im]
      exacts [Complex.arg_nonneg_iff.2 hz.1, Complex.arg_le_pi z], Complex.exp_log hz.2⟩
  rw [ScaledHalfPlane.endTerm, arg_exp_of_mem hw, ← hR.conj_smul_gaugePotential hΦ hG hGb hd hw,
    inv_smul_smul₀ ((map_ne_zero _).2 (Complex.exp_ne_zero w))]

/-- The cylinder has index zero. -/
theorem IsCap.hasIndex_cylinder (h : C.IsCap r) (hR : C.IsStatic R) :
    (C.cylinder R r).HasIndex 0 := by
  obtain ⟨Φ, T, n, hΦ, hT, -⟩ := h.exists_isGaugedBy_cylinder hR
  exact ⟨.of_top (top := C) (R := R) h.hasIndex.1 hΦ.contDiffOn_potential
    (fun _ => by simpa using hR.1) (fun s hs => hR.frame_cylinder hs)
    fun z hz hz' => hR.potential_cylinder hz hz', fun j => j.elim0, _, _, fun _ => n, hΦ,
    fun _ => hT, by simp⟩

/-- The cylinder is framed without equations. -/
theorem IsCap.isFramedBy_cylinder (h : C.IsCap r) (hR : C.IsStatic R)
    (Q : Fin 0 → (ℂ → Vec) → ℝ) : (C.cylinder R r).IsFramedBy Q := by
  have hi := h.hasIndex_cylinder hR
  obtain ⟨Φ, T, n, hΦ, hT, hterm⟩ := h.exists_isGaugedBy_cylinder hR
  have hX : (C.cylinder R r).IsMarkedBy {((0 : ℝ) : ℂ)} :=
    ⟨ScaledHalfPlane.isMarking_singleton (by simp), fun a => by simp⟩
  have hreg := hΦ.isRegular hi.1 hX hT (fun _ => rfl) fun z hz => by
    simpa using hterm z (by simpa using hz)
  obtain ⟨m, f, -, hf⟩ := hi.exists_isFramedBy hreg subset_rfl fun ξ hξ v _ h0 =>
    ⟨funext fun z => by
      by_cases hz : z ∈ puncturedHalf (C.cylinder R r).puncture
      exacts [h0 z hz, hξ.1 z hz], Subsingleton.elim _ _⟩
  obtain rfl : m = 0 := by exact_mod_cast hi.eq_of_isFramedBy hf
  rwa [Subsingleton.elim Q]

end EndOperator

end KnotContact

end
