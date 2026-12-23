/-
Lower bounds for the adjoint of the linearised equation at near connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut

/-!
# Dual bounds at near connections

A lower bound for the adjoint of the linearised equation passes to the gauge transforms of a
connection, and to near connections on a set: the averages of the perturbation on this set may only
depend on the set where the connections are near.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.deriv_gaugeTransform`: the derivative of a
  perturbation at a gauge transform.
* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.of_gaugeTransform`: gauge transforms.
* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.of_near`: near connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

open QuaternionBundle (conjForm)

/-- Conjugation by a quaternion of norm one. -/
private def conjMap {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : FormSpace →ₗᵢ[ℝ] FormSpace where
  toLinearMap := twistForm (fun _ : Unit => u⁻¹) ()
  norm_map' := PropertyP.norm_twistForm_apply (by rw [norm_inv, hu, inv_one])

private theorem conjMap_apply {M : Type*} {u : M → ℍ[ℝ]} {x : M} (hu : ‖u x‖ = 1)
    (a : M → FormSpace) : conjMap hu (a x) = conjForm u a x :=
  PiLp.ext fun i => (PropertyP.twistForm_apply _ _ _ _).trans (by rw [inv_inv]; rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A B a : M → FormSpace} {u : M → ℍ[ℝ]}

/-- **The derivative of a perturbation at a gauge transform**, where the averages are finite. -/
theorem deriv_gaugeTransform (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hu : u ∈ F.gaugeGroup) {x : M} (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) :
    P.deriv (F.gaugeTransform u A) (conjForm u a) x =
      conjForm u (P.deriv A a) x := by
  have h1 : (fun y => ‖conjForm u a y‖ₑ) = fun y => ‖a y‖ₑ := funext fun y => by
    rw [← conjMap_apply (hu.2 y), LinearIsometry.enorm_map]
  have h2 := hasDerivAt_toFun (P := P) (hA.gaugeTransform hu) (ha.conjForm hu) x (by rwa [h1])
  have h3 := (conjMap (hu.2 x)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_toFun (P := P) hA ha x hx)
  have h4 (s : ℝ) : P.toFun (F.gaugeTransform u A + s • conjForm u a) x =
      conjMap (hu.2 x) (P.toFun (A + s • a) x) := by
    rw [← QuaternionBundle.conjForm_smul, ← QuaternionBundle.gaugeTransform_add, conjMap_apply]
    exact PiLp.ext fun i => toFun_gaugeTransform (hA.add (ha.const_smul s)) hu x i
  exact (h2.unique (h3.congr_of_eventuallyEq (.of_forall h4))).trans (conjMap_apply (hu.2 x) _)

/-- **The dual bound at a gauge transform.** -/
theorem HasDualBound.of_gaugeTransform {U : Set M} {c : ℝ≥0}
    (h : P.HasDualBound (F.gaugeTransform u A) U c) (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) : P.HasDualBound A U c := by
  intro η q hη hη0 hηc hηU hq hηq
  have hn (a : M → FormSpace) (x : M) : ‖conjForm u a x‖ = ‖a x‖ := by
    rw [← conjMap_apply (hu.2 x), LinearIsometry.norm_map]
  have hs : Function.support (conjForm u η) = Function.support η := by
    ext x
    rw [Function.mem_support, Function.mem_support, ← norm_ne_zero_iff, hn, norm_ne_zero_iff]
  have hu' := QuaternionBundle.inv_mem_gaugeGroup hu
  have h1 : F.values.IsSmooth (conjForm u η) := by
    have h2 := (F.isParallelPairing_mul.flip.tensor T.values).isSmooth
      ((F.isParallelPairing_mul.tensor T.values).isSmooth hη hu.1) hu'.1
    refine (congrArg F.values.IsSmooth (funext fun x => PiLp.ext fun i => ?_)).mp h2
    exact (mul_assoc _ _ _).symm
  have h2 := h (conjForm u η) (conjForm u q) h1 ?_ ?_ ?_ ?_ ?_
  · rwa [eLpNorm_congr_norm_ae (ae_of_all _ (hn η)), eLpNorm_congr_norm_ae (ae_of_all _ (hn q))]
      at h2
  · intro x i
    refine (PropertyP.re_mul_comm _ _).trans ?_
    rw [mul_inv_cancel_left₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x), hη0]
  · rwa [HasCompactSupport, tsupport, hs]
  · rwa [tsupport, hs]
  · have h3 : Continuous fun p : (ℍ[ℝ] × ℍ[ℝ]) × FormSpace =>
        (WithLp.toLp 2 fun i => p.1.1 * p.2 i * p.1.2 : FormSpace) := by fun_prop
    have h4 := h3.comp_aestronglyMeasurable
      ((hu'.1.stronglyMeasurable.prodMk hu.1.stronglyMeasurable).aestronglyMeasurable.prodMk hq.1)
    exact hq.congr_norm h4 (ae_of_all _ fun x => (hn q x).symm)
  · intro b hb hbc
    obtain ⟨a, ha, hac, rfl⟩ : ∃ a, F.IsConnection a ∧ HasCompactSupport a ∧
        conjForm u a = b := by
      refine ⟨_, hb.conjForm hu', hbc.mono fun x hx h => hx (PiLp.ext fun i => ?_),
        funext fun x => PiLp.ext fun i => ?_⟩
      · simp [conjForm, h]
      · simp [conjForm, mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x]
    have hi (p q : M → FormSpace) (x : M) :
        ⟪conjForm u p x, conjForm u q x⟫ = ⟪p x, q x⟫ := by
      rw [← conjMap_apply (hu.2 x), ← conjMap_apply (hu.2 x), LinearIsometry.inner_map_map]
    refine Eq.trans (integral_congr_ae ?_) ((hηq a ha hac).trans
      (integral_congr_ae (ae_of_all _ fun x => (hi a q x).symm)))
    filter_upwards [ae_majorant_ne_top (P := P) ha.1 (ha.1.memLp 2 hac).eLpNorm_ne_top] with x hx
    have h3 := QuaternionBundle.deformation_gaugeTransform (A := A) (hu.1.isSmoothAt x)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x) (ha.1.isDiffAt x)
    rw [h3, deriv_gaugeTransform hA ha hu hx, inner_add_left, hi, hi, inner_add_left]

section Near

/-- The difference of the linearised equations at two connections. -/
private def difference (P : Perturbation F) (A B a : M → FormSpace) (x : M) : FormSpace :=
  PropertyP.formBracket (B x - A x) (a x) + (P.deriv B a x - P.deriv A a x)

omit [BoundarylessManifold I M] [T2Space M] in
/-- The difference at near connections is small in the mean. -/
private theorem eLpNorm_difference_le (hA : F.IsConnection A) (hB : F.IsConnection B)
    (ha : F.IsConnection a) {K L : Set M} {δ : ℝ≥0} (hKL : K ⊆ L)
    (hP : ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (P.majorant.toFun f) (P.majorant.toFun h) K)
    (hAB : ∀ x ∈ L, ‖A x - B x‖ ≤ δ) :
    eLpNorm (K.indicator (P.difference A B a)) 2 T.volume ≤
      ((32 + P.majorant.bound ^ 2) * δ : ℝ≥0) * eLpNorm a 2 T.volume := by
  have hw : F.IsConnection (B - A) := hB.sub hA
  have mw : Measurable fun x => min ‖B x - A x‖ₑ δ :=
    hw.1.stronglyMeasurable.enorm.min measurable_const
  have ma : Measurable fun x => ‖a x‖ₑ := ha.1.stronglyMeasurable.enorm
  have hδ {x : M} (hx : x ∈ L) : ‖B x - A x‖ₑ ≤ δ := by
    rw [← ofReal_norm, norm_sub_rev, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    exact hAB x hx
  have h1 : ∀ᵐ x ∂T.volume, P.majorant.toFun (fun x => min ‖B x - A x‖ₑ δ) x ≤
      P.majorant.bound * δ := by
    have h2 := (P.majorant.eLpNorm_le mw (p := ⊤) le_top).trans (mul_le_mul_right
      (eLpNormEssSup_le_of_ae_enorm_bound (C := δ) (ae_of_all _ fun x => min_le_right _ _)) _)
    filter_upwards [ae_le_eLpNormEssSup (μ := T.volume)
      (f := P.majorant.toFun fun x => min ‖B x - A x‖ₑ δ)] with x hx
    exact hx.trans h2
  have h2 : ∀ᵐ x ∂T.volume, ‖K.indicator (P.difference A B a) x‖ₑ ≤
      32 * δ * ‖a x‖ₑ + P.majorant.bound * δ * P.majorant.toFun (fun y => ‖a y‖ₑ) x := by
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have h3 := P.enorm_deriv_sub_le x hA ha hw
      rw [add_sub_cancel] at h3
      have h4 := hP (fun y => ‖(B - A) y‖ₑ) (fun x => min ‖B x - A x‖ₑ δ)
        (fun y hy => (min_eq_left (hδ hy)).symm) hxK
      refine (enorm_add_le _ _).trans (add_le_add ((PropertyP.enorm_formBracket_le _ _).trans ?_)
        (h3.trans ?_))
      · rw [mul_assoc]
        gcongr
        exact hδ (hKL hxK)
      · rw [h4]
        gcongr
    · rw [indicator_of_notMem hxK, enorm_zero]
      exact zero_le
  have h3 (r : ℝ≥0) (f : M → ℝ≥0∞) : eLpNorm (fun x => r * f x) 2 T.volume ≤
      r * eLpNorm f 2 T.volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => le_rfl) 2
  refine (eLpNorm_mono_enorm_ae h2).trans ((eLpNorm_add_le (ma.const_mul _).aestronglyMeasurable
    ((P.majorant.measurable ma).const_mul _).aestronglyMeasurable one_le_two).trans ?_)
  refine (add_le_add (h3 (32 * δ) _) ((h3 (P.majorant.bound * δ) _).trans
    (mul_le_mul_right (P.majorant.eLpNorm_le ma one_le_two) _))).trans_eq ?_
  rw [eLpNorm_enorm]
  push_cast
  ring

variable [SigmaCompactSpace M]

/-- The adjoint of a linear map on smooth sections which is bounded for the norm of `L²`. -/
private theorem exists_adjoint {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {Φ : F.smoothSections →ₗ[ℝ] (M → W)}
    (hΦ : ∀ w, AEStronglyMeasurable (Φ w) T.volume) {e : ℝ≥0}
    (he : ∀ w, eLpNorm (Φ w) 2 T.volume ≤ e * eLpNorm w.1 2 T.volume) {η : M → W}
    (hη : MemLp η 2 T.volume) : ∃ r : Lp V 2 T.volume, ‖r‖ₑ ≤ e * eLpNorm η 2 T.volume ∧
      ∀ w : F.smoothSections, ∫ x, ⟪Φ w x, η x⟫ ∂T.volume = ∫ x, ⟪w.1 x, r x⟫ ∂T.volume := by
  obtain ⟨b, hb⟩ := F.exists_extension Φ hΦ he
  have hv (w : F.smoothSections) : F.jetValue (F.smoothJet w) =ᵐ[T.volume] w.1 :=
    (MetricBundle.isJet_smoothJet w).fst_ae_eq
  have hbe (f : Lp V 2 T.volume) : ‖b f‖ ≤ e * ‖f‖ := by
    refine (F.denseRange_jetValue.comp F.denseRange_smoothJet F.jetValue.continuous).induction_on f
      (isClosed_le b.continuous.norm (continuous_const.mul continuous_norm)) fun w => ?_
    have h1 : ‖b (F.jetValue (F.smoothJet w))‖ₑ ≤ e * ‖F.jetValue (F.smoothJet w)‖ₑ := by
      rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae (hb w), eLpNorm_congr_ae (hv w)]
      exact he w
    simpa using ENNReal.toReal_mono (by finiteness) h1
  refine ⟨ContinuousLinearMap.adjoint b (hη.toLp η), ?_, fun w => ?_⟩
  · have h1 := ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.adjoint b).le_of_opNorm_le
      ((LinearIsometryEquiv.norm_map _ b).trans_le (b.opNorm_le_bound e.coe_nonneg hbe))
        (hη.toLp η))
    rwa [ENNReal.ofReal_mul e.coe_nonneg, ofReal_norm, ofReal_norm, ENNReal.ofReal_coe_nnreal,
      Lp.enorm_toLp] at h1
  · have h1 := ContinuousLinearMap.adjoint_inner_right b (F.jetValue (F.smoothJet w)) (hη.toLp η)
    rw [L2.inner_def, L2.inner_def] at h1
    refine Eq.trans (integral_congr_ae ?_) (h1.symm.trans (integral_congr_ae ?_))
    · filter_upwards [hb w, hη.coeFn_toLp] with x h2 h3
      rw [h2, h3]
    · filter_upwards [hv w] with x h2
      rw [h2]

/-- The difference on a set is linear. -/
private def differenceOn (P : Perturbation F) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (S : Set M) : F.imaginaryForms.smoothSections →ₗ[ℝ] (M → FormSpace) where
  toFun w := S.indicator (P.difference A B fun y => toForm (w.1 y))
  map_add' v w := by
    have hv := QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet v).isSmooth
    have hw := QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet w).isSmooth
    have e : (fun y => toForm ((v + w).1 y)) =
        (fun y => toForm (v.1 y)) + fun y => toForm (w.1 y) := funext fun y => map_add toForm _ _
    rw [e, ← indicator_add']
    refine congrArg _ (funext fun x => ?_)
    rw [Pi.add_apply, difference, difference, difference, P.deriv_add hA hv hw,
      P.deriv_add hB hv hw, Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add]
    abel
  map_smul' c w := by
    have hw := QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet w).isSmooth
    have e : (fun y => toForm ((c • w).1 y)) = c • fun y => toForm (w.1 y) :=
      funext fun y => map_smul toForm _ _
    rw [e]
    refine Eq.trans (congrArg _ (funext fun x => ?_)) (indicator_const_smul S c _)
    rw [difference, difference, P.deriv_smul c hA hw, P.deriv_smul c hB hw, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, map_smul, smul_add, smul_sub]

/-- **The dual bound at near connections.** -/
theorem HasDualBound.of_near {U K L : Set M} {c δ : ℝ≥0} (h : P.HasDualBound B U c)
    (hB : F.IsConnection B) (hA : F.IsConnection A) (hKU : K ⊆ U) (hKL : K ⊆ L)
    (hP : ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (P.majorant.toFun f) (P.majorant.toFun h) K)
    (hAB : ∀ x ∈ L, ‖A x - B x‖ ≤ δ) (hδ : c * ((32 + P.majorant.bound ^ 2) * δ) ≤ 1 / 2) :
    P.HasDualBound A K (2 * c) := by
  intro η q hη hη0 hηc hηK hq hηq
  set S := tsupport η
  have hs {a : M → FormSpace} (ha : F.IsConnection a) : F.values.IsSmooth (P.difference A B a) :=
    (F.isParallelPairing_formBracket.isSmooth (hB.sub hA).1 ha.1).add
      ((P.isSmooth_deriv hB ha).sub (P.isSmooth_deriv hA ha))
  have hw (w : F.imaginaryForms.smoothSections) : F.IsConnection fun x => toForm (w.1 x) :=
    QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet w).isSmooth
  have hm (w : F.imaginaryForms.smoothSections) :
      AEStronglyMeasurable (P.differenceOn hA hB S w) T.volume :=
    (hs (hw w)).stronglyMeasurable.aestronglyMeasurable.indicator
      (isClosed_tsupport η).measurableSet
  have hn (f : M → ImaginaryForm 4) :
      eLpNorm (fun x => toForm (f x)) 2 T.volume = eLpNorm f 2 T.volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (f x))
  have hC (w : F.imaginaryForms.smoothSections) : eLpNorm (P.differenceOn hA hB S w) 2 T.volume ≤
      ((32 + P.majorant.bound ^ 2) * δ : ℝ≥0) * eLpNorm w.1 2 T.volume :=
    (eLpNorm_difference_le hA hB (hw w) (hηK.trans hKL) (fun f h hfh => (hP f h hfh).mono hηK)
      hAB).trans_eq (congrArg _ (hn w.1))
  have hη2 : MemLp η 2 T.volume := hη.memLp 2 hηc
  obtain ⟨r, hr, hr'⟩ := exists_adjoint hm hC hη2
  have hr2 : MemLp (fun x => toForm (r x)) 2 T.volume :=
    toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp r)
  have h1 := h η (q + fun x => toForm (r x)) hη hη0 hηc (hηK.trans hKU) (hq.add hr2)
    fun a ha hac => ?_
  · rw [Lp.enorm_def, ← hn] at hr
    replace h1 := h1.trans (mul_le_mul_right ((eLpNorm_add_le hq.1 hr2.1 one_le_two).trans
      (add_le_add_right hr _)) _)
    have h2 := hη2.eLpNorm_ne_top
    have h3 := hq.eLpNorm_ne_top
    lift eLpNorm η 2 T.volume to ℝ≥0 using h2 with X
    lift eLpNorm q 2 T.volume to ℝ≥0 using h3 with Y
    norm_cast at h1 ⊢
    rw [← NNReal.coe_le_coe] at h1 hδ ⊢
    push_cast at h1 hδ ⊢
    nlinarith [mul_le_mul_of_nonneg_right hδ X.coe_nonneg]
  · obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet
      (hac.comp_left (map_zero imaginaryPart))
    let w : F.imaginaryForms.smoothSections := ⟨_, J, hJ⟩
    have hwa : (fun x => toForm (w.1 x)) = a := funext fun x => toForm_imaginaryPart (ha.2 x)
    have h2 (x : M) : ⟪F.deformation B a x + P.deriv B a x, η x⟫ =
        ⟪F.deformation A a x + P.deriv A a x, η x⟫ + ⟪P.differenceOn hA hB S w x, η x⟫ := by
      by_cases hx : x ∈ S
      · rw [← inner_add_left]
        refine congrArg (⟪·, η x⟫) (Eq.trans ?_ (congrArg _ (indicator_of_mem hx _).symm))
        rw [hwa, QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq, difference,
          map_sub, sub_apply]
        abel
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have h3 : F.values.IsSmooth fun x => F.deformation A a x + P.deriv A a x :=
      (MetricBundle.isSmooth_iff.2 fun x => QuaternionBundle.isSmoothAt_deformation
        (hA.1.isSmoothAt x) (ha.1.isSmoothAt x)).add (P.isSmooth_deriv hA ha)
    have h4 : Integrable (fun x => ⟪F.deformation A a x + P.deriv A a x, η x⟫) T.volume :=
      (h3.contMDiff_inner hη).continuous.integrable_of_hasCompactSupport
        (hηc.mono fun x hx h => hx (by simp [h]))
    have h5 : MemLp w.1 2 T.volume := (MetricBundle.isJet_smoothJet w).isSmooth.memLp 2
      (hac.comp_left (map_zero imaginaryPart))
    have h6 : MemLp (P.differenceOn hA hB S w) 2 T.volume :=
      ⟨hm w, (hC w).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h5.eLpNorm_lt_top)⟩
    simp only [h2]
    rw [integral_add h4 (integrable_inner_of_memLp h6 hη2), hηq a ha hac, hr', ← integral_add
      (integrable_inner_of_memLp (ha.1.memLp 2 hac) hq) (integrable_inner_of_memLp h5 (Lp.memLp r))]
    refine integral_congr_ae (ae_of_all _ fun x => ((inner_add_right _ _ _).trans ?_).symm)
    exact congrArg _ ((congrArg (⟪·, toForm (r x)⟫) (congrFun hwa x).symm).trans
      (toForm.inner_map_map _ _))

end Near

end FurtherProofs.InstantonKnot.Perturbation
