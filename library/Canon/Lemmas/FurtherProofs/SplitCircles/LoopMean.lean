/-
The gradient of the mean of the real parts of holonomies.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SystemTerm
import Canon.Lemmas.FurtherProofs.SplitCircles.PointValues

/-!
# Means of holonomies

The means of the real parts of the holonomies around the loops of a system are functions on the
space of connections.  Their gradients lie along the loops and are given by the holonomies.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.turned`: the holonomies from a time on.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.hasDerivAt_integral_re`: the derivatives of the means.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_sliceTerm_re`: their gradients.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) {ψ : Plane → ℝ} {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Compact parts of the tori of a system of loops. -/
theorem isCompact_image_loop (j : ι) {C : Set Plane} (hC : IsCompact C) :
    IsCompact (S.loop j '' univ ×ˢ C) := by
  have h1 : S.loop j '' univ ×ˢ C = S.loop j '' Icc 0 (2 * Real.pi) ×ˢ C := by
    refine (image_subset_iff.2 fun p hp => ?_).antisymm
      (image_mono (prod_mono_left (subset_univ _)))
    obtain ⟨t, ht, h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => S.loop j (t, p.2))
      (fun t => S.loop_add j t p.2) Real.two_pi_pos p.1
    exact ⟨(t, p.2), ⟨Ico_subset_Icc_self ht, hp.2⟩, h.symm⟩
  exact h1 ▸ (isCompact_Icc.prod hC).image (S.contMDiff_loop j).continuous

/-- The holonomy of the loops of a system from a time on. -/
def turned (j : ι) (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : ℍ[ℝ] :=
  PropertyP.transport (fun s => S.form j A (s, p.2)) p.1 * S.holonomy A p.2 j *
    star (PropertyP.transport (fun s => S.form j A (s, p.2)) p.1)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- These holonomies are continuous. -/
theorem continuous_turned [Fintype ι] (j : ι) {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) : Continuous (S.turned j A) := by
  have h1 := (PathSpace.contDiff_transport (S.contDiff_form_const j hA.1)
    (S.re_form j hA.2)).continuous
  have h2 : Continuous fun p : ℝ × Plane => S.holonomy A p.2 j :=
    (continuous_apply j).comp ((S.contDiff_holonomy hA.path).continuous.comp
      (f := fun p : ℝ × Plane => ((0 : ℝ), p.2)) (by fun_prop))
  exact (h1.mul h2).mul (PropertyP.conjugation.continuous.comp h1)

/-- **The derivative of the mean of the real parts of the holonomies.** -/
theorem hasDerivAt_integral_re [Fintype ι] (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hA : F.IsConnectionPath A) (j : ι) (r : ℝ) :
    HasDerivAt (fun r => ∫ y, ψ y * (S.holonomy (A r) y j).re)
      (∫ p in Ioo 0 (2 * Real.pi) ×ˢ univ, ψ p.2 * ⟪(S.turned j (A r) p).im,
        S.form j (fun x => deriv (fun r => A r x) r) p⟫) r := by
  have h0 {y : Plane} (hy : y ∉ tsupport ψ) : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have h1 : ContDiff ℝ ∞ fun z : ℝ × Plane => ψ z.2 * (S.holonomy (A z.1) z.2 j).re :=
    (hψ.comp contDiff_snd).mul (PropertyP.realPart.contDiff.comp
      (contDiff_pi.1 (S.contDiff_holonomy hA) j))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Plane => ψ z.2 * (S.holonomy (A z.1) z.2 j).re :=
    h1.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have h3 := (hasFDerivAt_integral_of_compact (μ := volume) isOpen_univ h2.contMDiffOn hψc
    (fun r y hy => by rw [h0 hy, zero_mul]) (mem_univ r)).differentiableAt.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, fderiv_integral_of_compact isOpen_univ h2.contMDiffOn hψc
    (fun r y hy => by rw [h0 hy, zero_mul]) (mem_univ r)] at h3
  refine h3.congr_deriv ?_
  have hr := hA.isConnection r
  have ha : F.IsConnection fun x => deriv (fun r => A r x) r := hA.velocity.isConnection r
  set a := fun x => deriv (fun r => A r x) r
  have h4 : Continuous fun p : ℝ × Plane => ψ p.2 * ⟪(S.turned j (A r) p).im, S.form j a p⟫ :=
    (hψ.continuous.comp continuous_snd).mul ((PropertyP.imaginaryPart.continuous.comp
      (S.continuous_turned j hr)).inner (S.contDiff_form_const j ha.1).continuous)
  have h5 : IntegrableOn (fun p : ℝ × Plane => ψ p.2 * ⟪(S.turned j (A r) p).im, S.form j a p⟫)
      (Ioo 0 (2 * Real.pi) ×ˢ univ) := by
    refine (h4.continuousOn.integrableOn_compact ((isCompact_Icc (a := 0)
      (b := 2 * Real.pi)).prod hψc)).of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
    rw [h0 fun h => hp.2 ⟨Ioo_subset_Icc_self hp.1.1, h⟩, zero_mul]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h5
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h5,
    Measure.restrict_univ]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [fderiv_apply_one_eq_deriv]
  have h6 := (PropertyP.realPart.hasFDerivAt.comp_hasDerivAt r
    (S.hasDerivAt_holonomy_apply hA j y r)).const_mul (ψ y)
  refine h6.deriv.trans ?_
  rw [integral_const_mul]
  congr 1
  set x := S.holonomy (A r) y j
  have h7 : Continuous fun t => S.carried j (A r) a (t, y) := S.continuous_carried j hr ha.1 y
  have h8 (t : ℝ) : (x * S.carried j (A r) a (t, y)).re =
      -⟪(S.turned j (A r) (t, y)).im, S.form j a (t, y)⟫ := by
    have h := S.re_carried j hr ha (t, y)
    rw [inner_im_left _ (S.re_form j ha.2 (t, y)), turned, inner_mul_right_eq, inner_mul_left_eq,
      star_star, ← mul_assoc]
    change (x * S.carried j (A r) a (t, y)).re = -⟪x, S.carried j (A r) a (t, y)⟫
    simp [Quaternion.re_mul, Quaternion.inner_def, h]
    ring
  have h9 := (PropertyP.realPart ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] x).intervalIntegral_comp_comm
    (h7.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (map_neg PropertyP.realPart _).trans ((congrArg Neg.neg h9.symm).trans ?_)
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact neg_eq_iff_eq_neg.2 (h8 t)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [BoundarylessManifold I N] [SigmaCompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **The mean of the real parts of the holonomies** is a slice term with the gradient from the
holonomies. -/
theorem exists_sliceTerm_re (S : LoopSystem F Unit) (hS : IsOpen S.core)
    (hinj : InjOn (S.loop ()) (Ioo 0 (2 * Real.pi) ×ˢ S.core)) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S.core) {b : Module.Basis (Fin 3) ℝ (ℝ × Plane)}
    (hb : b.addHaar = volume) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ DependsOn P.majorant.toFun S.tori) ∧
      (∀ A, P.function A = -∫ y, ψ y * (S.holonomy A y ()).re) ∧
      ∀ A, F.IsConnection A → (∀ p ∈ Ioo 0 (2 * Real.pi) ×ˢ S.core,
        |Matrix.det (.of fun i j : Fin 3 => T.coeff j (S.loop () p)
          (mfderiv 𝓘(ℝ, ℝ × Plane) I (S.loop ()) p (b i)))| • P.toFun A (S.loop () p) =
            (S.gauge ()).dual p (-(ψ p.2 • (S.turned () A p).im))) ∧
        ∀ x ∉ S.loop () '' univ ×ˢ tsupport ψ, P.toFun A x = 0 := by
  have hf (u : ℍ[ℝ]) (hu : ‖u‖ = 1) (x : Unit → ℍ[ℝ]) : -(u * x () * star u).re = -(x ()).re := by
    have h : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp; ring
    rw [h, ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  obtain ⟨P, hP, hPf⟩ := S.exists_sliceTerm (f := fun x => -(x ()).re)
    (PropertyP.realPart.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] ())).neg hf hψ hψc hψS
  simp only [mul_neg, integral_neg] at hPf
  refine ⟨P, hP, hPf, fun A hA => ?_⟩
  have h0 {y : Plane} (hy : y ∉ tsupport ψ) : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have h1 (a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (ha : F.IsConnection a) :
      ∫ x, ⟪P.toFun A x, a x⟫ ∂T.volume = -∫ p in Ioo 0 (2 * Real.pi) ×ˢ univ,
        ψ p.2 * ⟪(S.turned () A p).im, S.form () a p⟫ := by
    have h2 := P.hasDerivAt_function 0 (hA.line ha)
    have h3 := (S.hasDerivAt_integral_re hψ hψc (hA.line ha) () 0).neg
    have h4 : (fun x => deriv (fun s : ℝ => (A + s • a) x) 0) = a := funext fun x => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a x)).const_add (A x) |>.deriv
    simp only [congrFun h4, zero_smul, add_zero] at h2 h3
    refine h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp only [hPf, Pi.neg_apply]
  have hP0 : F.IsConnection (P.toFun A) := (P.isConnectionPath hA.path).isConnection 0
  have h2 (p) (hp : p ∈ Ioo 0 (2 * Real.pi) ×ˢ S.core) : S.bump p = 1 :=
    S.bump_eq_one ⟨by linarith [hp.1.1, S.width_pos],
      by linarith [hp.1.2, S.width_pos, Real.pi_pos]⟩ hp.2
  constructor
  · intro p hp
    refine (S.gauge ()).abs_det_smul_eq (w := fun p => -(ψ p.2 • (S.turned () A p).im))
      (S.contMDiff_loop ()) hb (isOpen_Ioo.prod hS) (fun p hp =>
      S.tsupport_bump (subset_tsupport _ (by simp [h2 p hp]))) hinj
        (fun p hp => S.injective_mfderiv () (S.norm_lt hp.2).le)
        hP0 ?_ ?_ (fun a ha ha0 => ?_) hp
    · exact ((hψ.continuous.comp continuous_snd).smul (PropertyP.imaginaryPart.continuous.comp
        (S.continuous_turned () hA))).neg.continuousOn
    · simp
    · rw [h1 a ha, ← integral_neg]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioo.prod
        MeasurableSet.univ) (prod_mono_right (subset_univ S.core)) fun p hp => ?_).trans
          (setIntegral_congr_fun (measurableSet_Ioo.prod hS.measurableSet) fun p hp => ?_)
      · rw [h0 fun h => hp.2 ⟨hp.1.1, hψS h⟩, zero_mul, neg_zero]
      · simp only [form, h2 p hp, one_smul, inner_neg_left, real_inner_smul_left]
  · refine fun x hx => hP0.eq_zero_of_forall_integral (O := (S.loop () '' univ ×ˢ tsupport ψ)ᶜ) ?_
      (fun a ha ha0 => ?_) hx
    · exact (S.isCompact_image_loop () hψc).isClosed.isOpen_compl
    · rw [h1 a ha, neg_eq_zero]
      refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p.2 ∈ tsupport ψ
      · have h3 : a (S.loop () p) = 0 := ha0 _ fun h => h ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
        simp [form, LoopGauge.along_apply, h3]
      · simp [h0 hp]

end FurtherProofs.InstantonKnot.LoopSystem
