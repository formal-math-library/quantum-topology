/-
Isomorphisms of two bundles over the same orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Isomorphism.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap

/-!
# Isomorphisms of two bundles over the same orbifold

An isomorphism of two bundles of quaternion algebras carries one-forms along, and the reference
connections differ by a one-form. If this one-form is bounded, then the one-forms of class `L²_1`
correspond, too. Such an isomorphism need not be the identity far out: there it may be a gauge
transformation of the slices, which does not extend to the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn F' F U b`: the isomorphisms `U` of the
  fibres carry the bundle `F'` to `F`, and the reference connections differ by `b`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.variation`: the imaginary one-forms which
  correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_jetEquiv`: one-forms of class
  `L²_1`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_lpEquiv`: square integrable ones.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm formMap formMap_formMap formMap_one_apply imaginaryEquiv norm_formMap_one toForm
  toForm_imaginaryEquiv)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Square integrable functions for equal measures. -/
private theorem exists_lpCongr {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ ν : Measure X} (h : μ = ν) :
    ∃ e : Lp V 2 μ ≃L[ℝ] Lp V 2 ν, ∀ f, e f =ᵐ[ν] f := by
  subst h
  exact ⟨.refl ℝ _, fun _ => .rfl⟩

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T T' : MetricFrame I M n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The isomorphisms `U` of the fibres are an isomorphism of two bundles over the same orbifold.
The reference connections differ by the bounded one-form `b`. -/
structure IsTurn (F' : QuaternionBundle T') (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  isBundleMap : F'.IsBundleMap F (.refl M) U (fun _ => 1) b
  exists_norm_le : ∃ C, ∀ x, ‖b x‖ ≤ C

namespace IsTurn

variable (h : F'.IsTurn F U b)
include h

theorem symm_mul (x : M) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
  (U x).injective (by simp [h.isBundleMap.map_mul])

/-- The one-forms with imaginary values which correspond. -/
def variation (x : M) : ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  imaginaryEquiv (A := 1) (by simp) (h.symm_mul x)

theorem toForm_variation (x : M) (a : ImaginaryForm n) :
    toForm (h.variation x a) = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  toForm_imaginaryEquiv _ _ a

theorem norm_variation (x : M) (a : ImaginaryForm n) : ‖h.variation x a‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_variation, norm_formMap_one, toForm.norm_map]

variable [I.Boundaryless]

/-- The inverse isomorphisms. -/
theorem symm : F.IsTurn F' (fun x => (U x).symm)
    fun x => -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) := by
  have h1 := h.isBundleMap.symm h.isBundleMap.isPositive
  simp only [inv_one] at h1
  refine ⟨h1, h.exists_norm_le.imp fun C hC x => ?_⟩
  rw [norm_neg, norm_formMap_one]
  exact hC x

private theorem symm_variation_variation (x : M) (a : ImaginaryForm n) :
    h.symm.variation x (h.variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

private theorem variation_symm_variation (x : M) (a : ImaginaryForm n) :
    h.variation x (h.symm.variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

/-- The covariant derivatives of one-forms which correspond. -/
private theorem exists_norm_gradient_le : ∃ C : ℝ, ∀ {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x},
    F.forms.IsDiffAt a x →
      ‖F'.forms.gradient (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x‖ ≤
        C * (‖F.forms.gradient a x‖ + ‖a x‖) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  refine ⟨1 + √n * (1 + √n * (2 * |C|)), fun {a x} ha => ?_⟩
  have h1 (i : Fin n) : ‖F'.forms.deriv i
      (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x‖ ≤
        ‖F.forms.gradient a x‖ + √n * (2 * |C| * ‖a x‖) := by
    have h2 : F'.forms.deriv i (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.forms.deriv i a x) -
          WithLp.toLp 2 fun j => ⁅b x i, (U x).symm (a x j)⁆ := PiLp.ext fun j => by
      refine (h.isBundleMap.forms_deriv_eq (fun _ _ => one_mem _) trivial ha i j).trans ?_
      rw [PiLp.sub_apply, formMap_one_apply, formMap_one_apply]
      simp [Matrix.one_apply]
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add ?_
      (InstantonKnot.MetricBundle.norm_le_of_forall (by positivity) fun j => ?_))
    · rw [norm_formMap_one]
      exact PiLp.norm_apply_le (F.forms.gradient a x) i
    · rw [PiLp.toLp_apply, Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, LinearIsometryEquiv.norm_map]
      nlinarith [mul_le_mul ((PiLp.norm_apply_le (b x) i).trans ((hC x).trans (le_abs_self C)))
        (PiLp.norm_apply_le (a x) j) (norm_nonneg _) (abs_nonneg C)]
  refine (InstantonKnot.MetricBundle.norm_le_of_forall (by positivity) h1).trans ?_
  have h3 := norm_nonneg (F.forms.gradient a x)
  have h4 := norm_nonneg (a x)
  have h5 := Real.sqrt_nonneg n
  have h6 := abs_nonneg C
  nlinarith [mul_nonneg h5 h4, mul_nonneg h5 h3, mul_nonneg (mul_nonneg h5 h5) (mul_nonneg h6 h3)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The volumes agree.** -/
theorem volume_eq : T'.volume = T.volume := by
  have h1 : T'.IsIdentification T (.refl M) := fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h.isBundleMap.exists_lift hx
    refine ⟨e, he.toIsLift, fun i {y} hy hy' => ?_⟩
    rw [he.isBundleMap.mfderiv_frame i hy, (he.apply_eq hy hy').2.1]
    simp [Matrix.one_apply]
  simpa using h1.map_restrict

variable [T2Space M]

private theorem exists_jetMap :
    ∃ Φ : F.imaginaryForms.jets →L[ℝ] F'.imaginaryForms.jets,
      ∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
        F'.imaginaryForms.IsJet (Φ J).1 fun x => h.variation x (w x) := by
  obtain ⟨C, hC⟩ := h.exists_norm_gradient_le
  have h0 (u : M → ImaginaryForm n) : (fun x => toForm (h.variation x (u x))) = fun x =>
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (u x)) : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
    funext fun x => h.toForm_variation x (u x)
  have h1 (u : M → ImaginaryForm n) (hu : F.imaginaryForms.IsSmooth u) :
      F'.imaginaryForms.IsSmooth fun x => h.variation x (u x) := by
    have h2 : F'.IsConnection fun x => toForm (h.variation x (u x)) := by
      refine ⟨?_, fun x => InstantonKnot.re_toForm _⟩
      rw [h0]
      exact MetricBundle.isSmooth_iff.2 fun x => h.isBundleMap.isSmoothAt_form
        (A := fun y => toForm (u y)) trivial ((isConnection_toForm hu).1.isSmoothAt _)
    simpa only [InstantonKnot.imaginaryPart_toForm] using h2.isSmooth_imaginaryPart
  have h2 (u : M → ImaginaryForm n) (hu : F.imaginaryForms.IsSmooth u) (x : M) :
      ‖F'.imaginaryForms.gradient (fun z => h.variation z (u z)) x‖ ≤
        (1 + C.toNNReal : ℝ≥0) * (‖F.imaginaryForms.gradient u x‖ + ‖u x‖) := by
    have h3 := hC ((isConnection_toForm hu).1.isDiffAt x)
    rw [← h0] at h3
    refine (MetricBundle.norm_gradient_restrict F'.isInvariant_imaginary.forms _ x).trans_le
      (h3.trans ?_)
    refine (mul_le_mul_of_nonneg_right ((Real.le_coe_toNNReal C).trans (NNReal.coe_le_coe.2
      (le_add_of_nonneg_left zero_le))) (by positivity)).trans_eq (congrArg _ (congrArg₂ (· + ·)
        (MetricBundle.norm_gradient_restrict F.isInvariant_imaginary.forms u x).symm
          (toForm.norm_map _)))
  have hC1 : (1 : ℝ≥0) ≤ 1 + C.toNNReal := le_add_of_nonneg_right zero_le
  obtain ⟨Φ, -, hΦ⟩ := MetricBundle.exists_jetMap_along (T := T) (T' := T') (F := F.imaginaryForms)
    (F' := F'.imaginaryForms) continuous_id (fun s hs => hs)
    (Y := fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) (C := 1 + C.toNNReal)
    ((Measure.map_id.trans h.volume_eq).trans_le (Measure.le_iff'.2 fun s => by
      rw [Measure.smul_apply]
      exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hC1))) hC1 h1 (.of_forall fun x =>
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
          (h.norm_variation x a).trans_le (one_mul _).ge).trans hC1)
    fun u hu => .of_forall (h2 u hu)
  exact ⟨Φ, hΦ⟩

/-- **The square integrable one-forms correspond.** -/
theorem exists_lpEquiv :
    ∃ e : Lp (ImaginaryForm n) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T'.volume,
      ∀ f, e f =ᵐ[T'.volume] fun x => h.variation x (f x) := by
  have key {T T' : MetricFrame I M n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
      {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b} (h : F'.IsTurn F U b) :
      MemLp (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) ∞ T'.volume := by
    have h1 : AEStronglyMeasurable
        (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) T'.volume := by
      have h2 : MetricBundle.IsFibreMap F'.forms F.forms (.refl M) fun y =>
          formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := h.isBundleMap.isFibreMap_forms
      have h3 : Measure.QuasiMeasurePreserving (id : M → M) T'.volume T.volume := by
        rw [h.volume_eq]
        exact .id _
      exact (continuous_const.clm_comp (continuous_id.clm_comp
        continuous_const)).comp_aestronglyMeasurable (h2.aestronglyMeasurable rfl h3)
    exact memLp_top_of_bound h1 1 (ae_of_all _ fun x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        (h.norm_variation x a).trans_le (one_mul _).ge)
  have hs : MemLp (fun x => (h.symm.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) ∞
      T'.volume := by
    rw [h.volume_eq]
    exact key h.symm
  obtain ⟨c, hc⟩ := exists_lpCongr (V := ImaginaryForm n) h.volume_eq.symm
  let e : Lp (ImaginaryForm n) 2 T'.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T'.volume :=
    .equivOfInverse (fieldMulL _ _ (key h)) (fieldMulL _ _ hs) (fun f => Lp.ext (by
      filter_upwards [coeFn_fieldMulL hs (fieldMulL _ _ (key h) f), coeFn_fieldMulL (key h) f]
        with x h1 h2 using h1.trans ((congrArg _ h2).trans (h.symm_variation_variation x _))))
      fun f => Lp.ext (by
        filter_upwards [coeFn_fieldMulL (key h) (fieldMulL _ _ hs f), coeFn_fieldMulL hs f]
          with x h1 h2 using h1.trans ((congrArg _ h2).trans (h.variation_symm_variation x _)))
  refine ⟨c.trans e, fun f => ?_⟩
  filter_upwards [coeFn_fieldMulL (key h) (c f), hc f] with x h1 h2
  exact h1.trans (congrArg _ h2)

/-- **The one-forms of class `L²_1` correspond.** -/
theorem exists_jetEquiv :
    ∃ e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets,
      (∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm n), F'.imaginaryForms.IsJet (e J).1
        (fun x => h.variation x (w x)) ↔ F.imaginaryForms.IsJet J.1 w) ∧
      ∀ J, F'.imaginaryForms.jetValue (e J) =ᵐ[T'.volume]
        fun x => h.variation x (F.imaginaryForms.jetValue J x) := by
  obtain ⟨Φ, hΦ⟩ := h.exists_jetMap
  obtain ⟨Ψ, hΨ⟩ := h.symm.exists_jetMap
  have h1 (J : F'.imaginaryForms.jets) (w : M → ImaginaryForm n)
      (hJ : F'.imaginaryForms.IsJet J.1 fun x => h.variation x (w x)) :
      F.imaginaryForms.IsJet (Ψ J).1 w := by
    simpa only [h.symm_variation_variation] using hΨ J _ hJ
  have h2 (J : F.imaginaryForms.jets) : Ψ (Φ J) = J :=
    MetricBundle.jets_induction (P := fun J => Ψ (Φ J) = J)
      (isClosed_eq (Ψ.continuous.comp Φ.continuous) continuous_id)
      (fun J w _ hJ => Subtype.ext ((h1 _ w (hΦ J w hJ)).eq hJ)) J
  have h3 (J : F'.imaginaryForms.jets) : Φ (Ψ J) = J :=
    MetricBundle.jets_induction (P := fun J => Φ (Ψ J) = J)
      (isClosed_eq (Φ.continuous.comp Ψ.continuous) continuous_id)
      (fun J w _ hJ => Subtype.ext (MetricBundle.IsJet.eq (w := w) (by
        simpa only [h.variation_symm_variation] using hΦ _ _ (hΨ J w hJ)) hJ)) J
  obtain ⟨p, hp⟩ := h.exists_lpEquiv
  refine ⟨.equivOfInverse Φ Ψ h2 h3, fun J w => ⟨fun hJ => h2 J ▸ h1 _ w hJ, hΦ J w⟩, fun J => ?_⟩
  have h5 (J : F.imaginaryForms.jets) (w : M → ImaginaryForm n)
      (hJ : F.imaginaryForms.IsJet J.1 w) : F.imaginaryForms.jetValue J =ᵐ[T'.volume] w := by
    rw [h.volume_eq]
    exact hJ.fst_ae_eq
  have h4 : F'.imaginaryForms.jetValue (Φ J) = p (F.imaginaryForms.jetValue J) :=
    MetricBundle.jets_induction
      (P := fun J => F'.imaginaryForms.jetValue (Φ J) = p (F.imaginaryForms.jetValue J))
      (isClosed_eq (F'.imaginaryForms.jetValue.continuous.comp Φ.continuous)
        (p.continuous.comp F.imaginaryForms.jetValue.continuous)) (fun J w _ hJ => Lp.ext (by
          filter_upwards [(hΦ J w hJ).fst_ae_eq, h5 J w hJ, hp (F.imaginaryForms.jetValue J)]
            with x h1 h2 h3 using h1.trans ((congrArg _ h2.symm).trans h3.symm))) J
  exact h4 ▸ hp _

end IsTurn

end QuaternionBundle

end FurtherProofs.Orbifold
