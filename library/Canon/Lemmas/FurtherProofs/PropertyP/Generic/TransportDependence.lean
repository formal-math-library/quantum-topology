/-
Transport along families of paths which are jointly of class `C^n` in the parameters and the time.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.CompactFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport

/-!
# Dependence of the transport on parameters

The transport over the unit interval is a smooth function on the Banach space of continuous
functions on the interval.  So the transport along a family of paths is as smooth in the parameters
as the family is in the parameters and the time, and its derivative is the first variation.

## Main definitions

* `FurtherProofs.PropertyP.transportMap`: the transport as a map between spaces of continuous
  functions.

## Main results

* `FurtherProofs.PropertyP.contDiff_transportMap`: this map is smooth.
* `FurtherProofs.PropertyP.contDiffAt_transport`: transport along families of paths.
-/

open scoped ContDiff Quaternion Topology unitInterval
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The imaginary part of a continuous function on the unit interval, continued to the line. -/
def continuedPath (β : C(I, ℍ[ℝ])) (s : ℝ) : ℍ[ℝ] :=
  (β (projIcc 0 1 zero_le_one s)).im

theorem isImaginaryPath_continuedPath (β : C(I, ℍ[ℝ])) : IsImaginaryPath (continuedPath β) :=
  ⟨imaginaryPart.continuous.comp (β.continuous.comp continuous_projIcc), fun _ => rfl⟩

theorem continuedPath_add (β α : C(I, ℍ[ℝ])) :
    continuedPath (β + α) = continuedPath β + continuedPath α :=
  funext fun _ => map_add imaginaryPart _ _

/-- The transport over the unit interval as a map between spaces of continuous functions. -/
def transportMap (β : C(I, ℍ[ℝ])) : C(I, ℍ[ℝ]) :=
  ⟨fun s => transport (continuedPath β) s,
    (continuous_transport (isImaginaryPath_continuedPath β).continuous).comp continuous_subtype_val⟩

/-- The primitive of a continuous function on the unit interval, as an operator. -/
def pathPrimitive : C(I, ℍ[ℝ]) →L[ℝ] C(I, ℍ[ℝ]) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun s => ∫ r in (0 : ℝ)..s, f (projIcc 0 1 zero_le_one r),
        (intervalIntegral.continuous_primitive
          (fun a b => (f.continuous.comp continuous_projIcc).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun f g => by
        ext1 s
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := fun c f => by
        ext1 s
        exact intervalIntegral.integral_smul c _ }
    1 fun f => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
        f.norm_coe_le_norm _).trans ?_
      rw [sub_zero, abs_of_nonneg s.2.1, mul_comm]
      exact mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg f)

theorem pathPrimitive_apply (f : C(I, ℍ[ℝ])) (s : I) :
    pathPrimitive f s = ∫ r in (0 : ℝ)..s, f (projIcc 0 1 zero_le_one r) := rfl

/-- The derivative of the transport, as a function of the transport. -/
def transportMapDeriv (u : C(I, ℍ[ℝ])) : C(I, ℍ[ℝ]) →L[ℝ] C(I, ℍ[ℝ]) :=
  -(ContinuousLinearMap.mul ℝ C(I, ℍ[ℝ]) u ∘L pathPrimitive ∘L
    ContinuousLinearMap.mulLeftRight ℝ C(I, ℍ[ℝ]) (conjugation.compLeftContinuous ℝ I u) u ∘L
      imaginaryPart.compLeftContinuous ℝ I)

theorem contDiff_transportMapDeriv : ContDiff ℝ ∞ transportMapDeriv := by
  unfold transportMapDeriv
  fun_prop

theorem pathSize_continuedPath_le (α : C(I, ℍ[ℝ])) : pathSize (continuedPath α) ≤ ‖α‖ := by
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((isImaginaryPath_continuedPath α).continuous.norm.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun s _ =>
      (norm_im_le _).trans (α.norm_coe_le_norm _)).trans_eq ?_
  simp

/-- **The first variation of the transport.** -/
theorem hasFDerivAt_transportMap (β : C(I, ℍ[ℝ])) :
    HasFDerivAt transportMap (transportMapDeriv (transportMap β)) β := by
  refine HasFDerivAt.of_isLittleO ((Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun γ => ?_)).trans_isLittleO ((Asymptotics.isLittleO_norm_pow_id
      one_lt_two).comp_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)))
  obtain ⟨α, rfl⟩ : ∃ α, γ = β + α := ⟨γ - β, by simp⟩
  simp only [one_mul, Function.comp_apply, norm_pow, norm_norm, add_sub_cancel_left]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
  have hb := isImaginaryPath_continuedPath β
  have ha := isImaginaryPath_continuedPath α
  have h1 : (transportMap (β + α) - transportMap β - transportMapDeriv (transportMap β) α) s =
      transport (continuedPath β) s * (transport (dressed (continuedPath β) (continuedPath α)) s -
        1 + ∫ r in (0 : ℝ)..s, dressed (continuedPath β) (continuedPath α) r) := by
    have h2 : pathPrimitive (conjugation.compLeftContinuous ℝ I (transportMap β) *
        imaginaryPart.compLeftContinuous ℝ I α * transportMap β) s =
          ∫ r in (0 : ℝ)..s, dressed (continuedPath β) (continuedPath α) r := by
      rw [pathPrimitive_apply]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le s.2.1] at hr
      have hr' : (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.2.2⟩)
      show star (transport (continuedPath β) (projIcc (0 : ℝ) 1 zero_le_one r)) * _ *
        transport (continuedPath β) (projIcc (0 : ℝ) 1 zero_le_one r) = _
      rw [hr']
      rfl
    show transport (continuedPath (β + α)) s - transport (continuedPath β) s -
      -(transport (continuedPath β) s * pathPrimitive (conjugation.compLeftContinuous ℝ I
        (transportMap β) * imaginaryPart.compLeftContinuous ℝ I α * transportMap β) s) = _
    rw [h2, continuedPath_add, hb.transport_add ha]
    noncomm_ring
  rw [h1, norm_mul, hb.norm_transport, one_mul]
  refine ((hb.dress ha).norm_transport_sub_one_add_le s.2).trans ?_
  rw [hb.pathSize_dressed]
  exact pow_le_pow_left₀ (pathSize_nonneg _) (pathSize_continuedPath_le α) 2

/-- **The transport is smooth.** -/
theorem contDiff_transportMap (n : ℕ) : ContDiff ℝ n transportMap := by
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun β =>
      (hasFDerivAt_transportMap β).continuousAt)
  | succ n ih =>
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨fun β => transportMapDeriv (transportMap β),
      (contDiff_transportMapDeriv.of_le (mod_cast le_top)).comp ih, hasFDerivAt_transportMap⟩

/-- The transport of zero. -/
theorem transport_const_zero (s : ℝ) : transport 0 s = 1 := by
  have h := IsImaginaryPath.zero.eq_transport_mul (u := fun _ => 1)
    (fun s => by simpa using hasDerivAt_const s (1 : ℍ[ℝ])) s
  rw [mul_one] at h
  exact h.symm

/-- The first variation of the transport at zero. -/
theorem transportDeriv_const_zero (a : ℝ → ℍ[ℝ]) :
    transportDeriv 0 a = -∫ s in (0 : ℝ)..1, a s := by
  simp only [transportDeriv, dressed, transport_const_zero, star_one, one_mul, mul_one]

/-- The transport is Lipschitz. -/
theorem IsImaginaryPath.norm_transport_sub_le {a b : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    (hb : IsImaginaryPath b) {s : ℝ} (hs : s ∈ I) :
    ‖transport a s - transport b s‖ ≤ pathSize (a - b) := by
  have hd : IsImaginaryPath (a - b) :=
    ⟨ha.continuous.sub hb.continuous, fun s => by simp [ha.re, hb.re]⟩
  have h := hb.transport_add hd s
  rw [add_sub_cancel] at h
  rw [h, ← mul_sub_one, norm_mul, hb.norm_transport, one_mul, ← hb.pathSize_dressed]
  exact (hb.dress hd).norm_transport_sub_one_le hs

/-- The transport over the unit interval depends on the function there only. -/
theorem IsImaginaryPath.transport_congr {a b : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    (hb : IsImaginaryPath b) (h : EqOn a b I) {s : ℝ} (hs : s ∈ I) :
    transport a s = transport b s := by
  have h1 : pathSize (a - b) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      simp [h hr]).trans intervalIntegral.integral_zero
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (h1 ▸ ha.norm_transport_sub_le hb hs))

universe u

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] {b : P → ℝ → ℍ[ℝ]} {z₀ : P}

/-- A family of paths which is jointly of class `C^n` is a map of this class to the continuous
functions on the unit interval. -/
theorem exists_contDiffAt_path (n : ℕ)
    (h : ∀ s ∈ I, ContDiffAt ℝ n (fun p : P × ℝ => b p.1 p.2) (z₀, s)) :
    ∃ B : P → C(I, ℍ[ℝ]), ContDiffAt ℝ n B z₀ ∧ ∀ᶠ z in 𝓝 z₀, ∀ s : I, B z s = b z s := by
  let K : Set (ULift.{u} ℝ) := ULift.down ⁻¹' I
  let f : P → ULift.{u} ℝ → ULift.{u} ℍ[ℝ] := fun z s => ULift.up (b z s.down)
  have hK : IsCompact K := (Homeomorph.ulift.isCompact_preimage).2 isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let e : ULift.{u} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
  let d : ULift.{u} ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := ContinuousLinearEquiv.ulift
  have hf : ∀ s ∈ K, ContDiffAt ℝ n (Function.uncurry f) (z₀, s) := fun s hs =>
    d.symm.contDiff.contDiffAt.comp _ ((h s.down hs).comp (z₀, s)
      (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)).contDiffAt)
  let j : C(I, K) := ⟨fun s => ⟨ULift.up s, s.2⟩, by fun_prop⟩
  let J : C(K, ULift.{u} ℍ[ℝ]) →L[ℝ] C(I, ℍ[ℝ]) :=
    (d : ULift.{u} ℍ[ℝ] →L[ℝ] ℍ[ℝ]).compLeftContinuous ℝ I ∘L
      ⟨(ContinuousMap.compRightAlgHom ℝ (ULift.{u} ℍ[ℝ]) j).toLinearMap,
        ContinuousMap.compRightAlgHom_continuous ℝ _ j⟩
  refine ⟨fun z => J (FurtherTheory.Faithful.onCompact K (f z)), J.contDiff.contDiffAt.comp z₀
    (FurtherTheory.Faithful.contDiffAt_onCompact_nat n hf), ?_⟩
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun z s => ContinuousAt (Function.uncurry f) (z, s)) fun s hs => by
      simpa using ((hf s hs).of_le (m := 0) (by simp)).eventually (by simp) |>.mono
        fun p hp => hp.continuousAt] with z hz s
  have hc : ContinuousOn (f z) K := fun s hs =>
    ((hz s hs).comp (f := fun s => (z, s)) (by fun_prop)).continuousWithinAt
  exact congrArg ULift.down (FurtherTheory.Faithful.onCompact_apply hc (j s))

/-- The transport of a function is that of its restriction to the unit interval. -/
theorem IsImaginaryPath.transportMap_apply {a : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    {β : C(I, ℍ[ℝ])} (h : ∀ s : I, β s = a s) (s : I) : transportMap β s = transport a s :=
  (isImaginaryPath_continuedPath β).transport_congr ha (fun s hs => by
    rw [continuedPath, projIcc_of_mem zero_le_one hs, h, eq_im (ha.re s)]) s.2

/-- **Transport along families of paths** is as smooth in the parameters as the family. -/
theorem contDiffAt_transport (n : ℕ) (hb : ∀ᶠ z in 𝓝 z₀, IsImaginaryPath (b z))
    (h : ∀ s ∈ I, ContDiffAt ℝ n (fun p : P × ℝ => b p.1 p.2) (z₀, s)) :
    ContDiffAt ℝ n (fun z => transport (b z) 1) z₀ := by
  obtain ⟨B, hB, hB'⟩ := exists_contDiffAt_path n h
  refine ((ContinuousMap.evalCLM ℝ (1 : I)).contDiff.contDiffAt.comp z₀
    ((contDiff_transportMap n).contDiffAt.comp z₀ hB)).congr_of_eventuallyEq ?_
  filter_upwards [hb, hB'] with z hz hz'
  exact (hz.transportMap_apply hz' 1).symm

/-- **The derivative of the transport** is the first variation along the derivative of the
family. -/
theorem fderiv_transport (hb : ∀ᶠ z in 𝓝 z₀, IsImaginaryPath (b z))
    (h : ∀ s ∈ I, ContDiffAt ℝ 1 (fun p : P × ℝ => b p.1 p.2) (z₀, s)) (v : P) :
    fderiv ℝ (fun z => transport (b z) 1) z₀ v =
      transportDeriv (b z₀) fun s => fderiv ℝ (fun z => b z s) z₀ v := by
  obtain ⟨B, hB, hB'⟩ := exists_contDiffAt_path 1 (by simpa using h)
  have hBd := (hB.differentiableAt (by simp)).hasFDerivAt
  have hB1 := hB'.self_of_nhds
  have h1 : HasFDerivAt (fun z => transport (b z) 1) _ z₀ :=
    ((ContinuousMap.evalCLM ℝ (1 : I)).hasFDerivAt.comp z₀
      ((hasFDerivAt_transportMap (B z₀)).comp z₀ hBd)).congr_of_eventuallyEq (by
        filter_upwards [hb, hB'] with z hz hz'
        exact (hz.transportMap_apply hz' 1).symm)
  have h2 : ∀ s : I, fderiv ℝ (fun z => b z s) z₀ v = fderiv ℝ B z₀ v s := fun s => by
    have h3 : HasFDerivAt (fun z => b z s) _ z₀ :=
      ((ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp z₀ hBd).congr_of_eventuallyEq (by
        filter_upwards [hB'] with z hz
        exact (hz s).symm)
    rw [h3.fderiv]
    rfl
  have h4 : ∀ s : I, (fderiv ℝ B z₀ v s).im = fderiv ℝ B z₀ v s := fun s => eq_im <| by
    have h5 : HasFDerivAt (fun z => realPart (B z s)) _ z₀ :=
      (realPart ∘L ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp z₀ hBd
    have h6 : HasFDerivAt (fun z => realPart (B z s)) (0 : P →L[ℝ] ℝ) z₀ :=
      (hasFDerivAt_const (0 : ℝ) z₀).congr_of_eventuallyEq (by
        filter_upwards [hb, hB'] with z hz hz'
        rw [realPart_apply, hz' s, hz.re])
    exact congrArg (fun D : P →L[ℝ] ℝ => D v) (h5.unique h6)
  have h5 := hb.self_of_nhds.transportMap_apply hB1
  rw [h1.fderiv]
  show -(transportMap (B z₀) 1 * ∫ r in (0 : ℝ)..1, _) = -(_ * _)
  rw [h5]
  refine congrArg (fun x => -(transport (b z₀) 1 * x)) (intervalIntegral.integral_congr
    fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  have h6 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs⟩ := projIcc_of_mem zero_le_one hs
  show star (transportMap (B z₀) (projIcc (0 : ℝ) 1 zero_le_one s)) *
    (fderiv ℝ B z₀ v (projIcc (0 : ℝ) 1 zero_le_one s)).im *
      transportMap (B z₀) (projIcc (0 : ℝ) 1 zero_le_one s) = _
  rw [h6, h5, h4, ← h2]
  rfl

end FurtherProofs.PropertyP
