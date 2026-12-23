/-
Isomorphisms of two bundles over the same four-manifold.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Isomorphisms of two bundles over the same four-manifold

An isomorphism of two bundles of quaternion algebras carries one-forms along, and the reference
connections differ by a one-form.  If this one-form is bounded, then the one-forms of class `L²_1`
correspond, too.  Such an isomorphism need not be the identity far out: there it may be a gauge
transformation of the slices, which does not extend to the manifold.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn F' F U b`: the isomorphisms `U` of the
  fibres carry the bundle `F'` to `F`, and the reference connections differ by `b`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.variation`: the imaginary one-forms which
  correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.exists_jetEquiv`: one-forms of class
  `L²_1`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.exists_lpEquiv`: square integrable ones.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The isomorphisms `U` of the fibres are an isomorphism of two bundles over the same manifold.
The reference connections differ by the bounded one-form `b`. -/
structure IsTurn (F' F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  isBundleMap : F'.IsBundleMap F (.refl M) U (fun _ => 1) b
  exists_norm_le : ∃ C, ∀ x, ‖b x‖ ≤ C

namespace IsTurn

variable (h : F'.IsTurn F U b)
include h

theorem symm_mul (x : M) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
  (U x).injective (by simp [h.isBundleMap.map_mul])

/-- The inverse isomorphisms. -/
theorem symm : F.IsTurn F' (fun x => (U x).symm)
    fun x => -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) := by
  have h1 := h.isBundleMap.symm (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
  simp only [inv_one] at h1
  refine ⟨h1, h.exists_norm_le.imp fun C hC x => ?_⟩
  rw [norm_neg, norm_formMap_one]
  exact hC x

/-- The one-forms with imaginary values which correspond. -/
def variation (x : M) : ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  imaginaryEquiv (A := 1) (by simp) (h.symm_mul x)

theorem toForm_variation (x : M) (a : ImaginaryForm n) :
    toForm (h.variation x a) = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  toForm_imaginaryEquiv _ _ a

private theorem symm_variation_variation (x : M) (a : ImaginaryForm n) :
    h.symm.variation x (h.variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

private theorem variation_symm_variation (x : M) (a : ImaginaryForm n) :
    h.variation x (h.symm.variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

theorem norm_variation (x : M) (a : ImaginaryForm n) : ‖h.variation x a‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_variation, norm_formMap_one, toForm.norm_map]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- One-forms of class `L²_1`. -/
theorem exists_isJetField [T2Space M] : ∃ C, MetricBundle.IsJetField F.forms F'.forms
      (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) C := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h0 (x : M) : 0 ≤ C := (norm_nonneg _).trans (hC x)
  set K : ℝ := 1 + √n * (1 + √n * (2 * |C|)) with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK0 : (1 : ℝ≥0) ≤ K.toNNReal := Real.one_le_toNNReal.2 hK1
  refine ⟨K.toNNReal, Measure.le_iff'.2 fun s => ?_, hK0, fun {a} ha => ?_, fun x => ?_,
    fun {a} x ha => ?_⟩
  · rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hK0)
  · exact MetricBundle.isSmooth_iff.2 fun x =>
      h.isBundleMap.isSmoothAt_form trivial (ha.isSmoothAt _)
  · refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_).trans hK0
    rw [norm_formMap_one, one_mul]
  · rw [Real.coe_toNNReal _ (zero_le_one.trans hK1)]
    have h1 (i : Fin n) : ‖F'.forms.deriv i
        (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x‖ ≤
          ‖F.forms.gradient a x‖ + √n * (2 * |C| * ‖a x‖) := by
      have h2 : F'.forms.deriv i (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
          formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.forms.deriv i a x) -
            WithLp.toLp 2 fun j => ⁅b x i, (U x).symm (a x j)⁆ := PiLp.ext fun j => by
        refine (h.isBundleMap.forms_deriv_eq (fun _ _ => one_mem _) trivial (ha.isDiffAt x) i
          j).trans ?_
        rw [PiLp.sub_apply, formMap_one_apply, formMap_one_apply]
        simp [Matrix.one_apply]
      rw [h2]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (MetricBundle.norm_le_of_forall (by positivity)
        fun j => ?_))
      · rw [norm_formMap_one]
        exact PiLp.norm_apply_le (F.forms.gradient a x) i
      · rw [PiLp.toLp_apply, Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, LinearIsometryEquiv.norm_map]
        nlinarith [mul_le_mul ((PiLp.norm_apply_le (b x) i).trans ((hC x).trans (le_abs_self C)))
          (PiLp.norm_apply_le (a x) j) (norm_nonneg _) (abs_nonneg C)]
    refine (MetricBundle.norm_le_of_forall (by positivity) h1).trans ?_
    rw [hK]
    have h3 := norm_nonneg (F.forms.gradient a x)
    have h4 := norm_nonneg (a x)
    have h5 := Real.sqrt_nonneg n
    have h6 := abs_nonneg C
    nlinarith [mul_nonneg h5 h4, mul_nonneg h5 h3, mul_nonneg (mul_nonneg h5 h5) (mul_nonneg h6 h3)]

private theorem exists_isJetField_imaginary [T2Space M] :
    ∃ C, MetricBundle.IsJetField F.imaginaryForms F'.imaginaryForms
      (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) C := by
  refine h.exists_isJetField.imp fun C hC => ?_
  exact (congrArg (fun Y : M → ImaginaryForm n →L[ℝ] ImaginaryForm n => MetricBundle.IsJetField
    F.imaginaryForms F'.imaginaryForms Y C) (funext fun x => ContinuousLinearMap.ext fun a =>
      Subtype.ext (h.toForm_variation x a).symm)).mp (hC.restrict F.isInvariant_imaginary.forms
        F'.isInvariant_imaginary.forms fun x a ha =>
          (h.toForm_variation x ⟨a, ha⟩) ▸ (h.variation x ⟨a, ha⟩).2)

/-- **The one-forms of class `L²_1` correspond.** -/
theorem exists_jetEquiv [BoundarylessManifold I M] [T2Space M] :
    ∃ e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets,
      (∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm n), F'.imaginaryForms.IsJet (e J).1
        (fun x => h.variation x (w x)) ↔ F.imaginaryForms.IsJet J.1 w) ∧
      ∀ J, F'.imaginaryForms.jetValue (e J) =ᵐ[T.volume]
        fun x => h.variation x (F.imaginaryForms.jetValue J x) := by
  obtain ⟨C, hC⟩ := h.exists_isJetField_imaginary
  obtain ⟨C', hC'⟩ := h.symm.exists_isJetField_imaginary
  obtain ⟨e, -, -, h3, h4, h5⟩ := hC.exists_jetEquiv hC' h.symm_variation_variation
    h.variation_symm_variation
  refine ⟨e, fun J w => ⟨fun hw => ?_, h3 J w⟩, h5⟩
  simpa [h.symm_variation_variation] using h4 _ _ hw

/-- **The square integrable one-forms correspond.** -/
theorem exists_lpEquiv :
    ∃ e : Lp (ImaginaryForm n) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T.volume,
      ∀ f, e f =ᵐ[T.volume] fun x => h.variation x (f x) := by
  have key {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b} (h : F'.IsTurn F U b) :
      MemLp (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) ∞ T.volume := by
    have h1 : StronglyMeasurable fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n) :=
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).comp_stronglyMeasurable
        (stronglyMeasurable_formMap (fun _ _ => stronglyMeasurable_const)
          h.symm.isBundleMap.isCovered.stronglyMeasurable)
    exact memLp_top_of_bound h1.aestronglyMeasurable 1 (ae_of_all _ fun x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        (h.norm_variation x a).trans_le (one_mul _).ge)
  refine ⟨.equivOfInverse (fieldMulL _ _ (key h)) (fieldMulL _ _ (key h.symm)) (fun f => Lp.ext ?_)
    fun f => Lp.ext ?_, fun f => coeFn_fieldMulL (key h) f⟩
  · filter_upwards [coeFn_fieldMulL (key h.symm) (fieldMulL _ _ (key h) f),
      coeFn_fieldMulL (key h) f] with x h1 h2
    exact h1.trans ((congrArg _ h2).trans (h.symm_variation_variation x _))
  · filter_upwards [coeFn_fieldMulL (key h) (fieldMulL _ _ (key h.symm) f),
      coeFn_fieldMulL (key h.symm) f] with x h1 h2
    exact h1.trans ((congrArg _ h2).trans (h.variation_symm_variation x _))

end IsTurn

end FurtherProofs.InstantonKnot.QuaternionBundle
