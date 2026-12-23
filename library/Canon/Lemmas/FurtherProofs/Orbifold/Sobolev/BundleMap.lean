/-
One-forms of class `L²_1` on isomorphic bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap

/-!
# One-forms on isomorphic bundles

A Riemannian orbifold may be described by several systems of frames and gauges.  Let two bundles of
quaternion algebras for two of these be isomorphic, and let their reference connections differ by a
bounded one-form.  Then the one-forms with imaginary values which are square integrable, or of class
`L²_1`, correspond.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.variation`: the one-forms with imaginary
  values at a point which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_jetEquiv`: one-forms of class
  `L²_1`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_lpEquiv`: square integrable ones.
-/

open scoped Manifold ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm formMap formMap_formMap formMap_one_apply imaginaryEquiv norm_formMap_one toForm
  toForm_imaginaryEquiv)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T T' : MetricFrame I M n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)

/-- The one-forms with imaginary values at a point which correspond. -/
def variation (x : M) : ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  imaginaryEquiv (A := 1) (by simp) fun p q => (U x).injective (a₁ := (U x).symm (p * q)) (by
    simp [h.map_mul])

include h

theorem toForm_variation (x : M) (a : ImaginaryForm n) :
    toForm (h.variation x a) = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) :=
  toForm_imaginaryEquiv _ _ a

private theorem norm_variation (x : M) (a : ImaginaryForm n) : ‖h.variation x a‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_variation, norm_formMap_one, toForm.norm_map]

variable [I.Boundaryless] (hT : T'.IsIdentification T (.refl M)) (hb : ∃ C, ∀ x, ‖b x‖ ≤ C)

section Symm

include hT

/-- The inverse isomorphisms. -/
theorem symm_refl : F.IsBundleMap F' (.refl M) (fun x => (U x).symm) (fun _ => 1)
    fun x => -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) := by
  have h1 := h.symm hT.isPositive
  simp only [inv_one] at h1
  exact h1

private theorem symm_variation (x : M) (a : ImaginaryForm n) :
    (h.symm_refl hT).variation x (h.variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

private theorem variation_symm (x : M) (a : ImaginaryForm n) :
    h.variation x ((h.symm_refl hT).variation x a) = a := toForm.injective <| by
  rw [toForm_variation, toForm_variation, LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

end Symm

include hb

/-- The covariant derivatives of one-forms which correspond. -/
private theorem exists_norm_gradient_le :
    ∃ C : ℝ, ∀ {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x}, F.forms.IsDiffAt a x →
      ‖F'.forms.gradient (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x‖ ≤
        C * (‖F.forms.gradient a x‖ + ‖a x‖) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨1 + √n * (1 + √n * (2 * |C|)), fun {a x} ha => ?_⟩
  have h1 (i : Fin n) : ‖F'.forms.deriv i
      (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x‖ ≤
        ‖F.forms.gradient a x‖ + √n * (2 * |C| * ‖a x‖) := by
    have h2 : F'.forms.deriv i (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.forms.deriv i a x) -
          WithLp.toLp 2 fun j => ⁅b x i, (U x).symm (a x j)⁆ := PiLp.ext fun j => by
      refine (h.forms_deriv_eq (fun _ _ => one_mem _) trivial ha i j).trans ?_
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

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
include hT

private theorem exists_jetMap :
    ∃ Φ : F.imaginaryForms.jets →L[ℝ] F'.imaginaryForms.jets,
      ∀ (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
        F'.imaginaryForms.IsJet (Φ J).1 fun x => h.variation x (w x) := by
  obtain ⟨C, hC⟩ := h.exists_norm_gradient_le hb
  have h0 (u : M → ImaginaryForm n) : (fun x => toForm (h.variation x (u x))) = fun x =>
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (u x)) : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
    funext fun x => h.toForm_variation x (u x)
  have h1 (u : M → ImaginaryForm n) (hu : F.imaginaryForms.IsSmooth u) :
      F'.imaginaryForms.IsSmooth fun x => h.variation x (u x) := by
    have h2 : F'.IsConnection fun x => toForm (h.variation x (u x)) := by
      refine ⟨?_, fun x => InstantonKnot.re_toForm _⟩
      rw [h0]
      exact MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_form (A := fun y => toForm (u y))
        trivial ((isConnection_toForm hu).1.isSmoothAt _)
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
    ((Measure.map_id.trans hT.volume_eq).trans_le (Measure.le_iff'.2 fun s => by
      rw [Measure.smul_apply]
      exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hC1))) hC1 h1 (.of_forall fun x =>
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
          (h.norm_variation x a).trans_le (one_mul _).ge).trans hC1)
    fun u hu => .of_forall (h2 u hu)
  exact ⟨Φ, hΦ⟩

/-- **The one-forms of class `L²_1` correspond.** -/
theorem exists_jetEquiv : ∃ e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets,
    ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm n),
      F'.imaginaryForms.IsJet (e J).1 (fun x => h.variation x (w x)) ↔
        F.imaginaryForms.IsJet J.1 w := by
  obtain ⟨Φ, hΦ⟩ := h.exists_jetMap hT hb
  obtain ⟨Ψ, hΨ⟩ := (h.symm_refl hT).exists_jetMap hT.symm <| hb.imp fun C hC x => by
    rw [norm_neg, norm_formMap_one]
    exact hC x
  have h1 (J : F'.imaginaryForms.jets) (w : M → ImaginaryForm n)
      (hJ : F'.imaginaryForms.IsJet J.1 fun x => h.variation x (w x)) :
      F.imaginaryForms.IsJet (Ψ J).1 w := by
    simpa only [h.symm_variation hT] using hΨ J _ hJ
  have h2 (J : F.imaginaryForms.jets) : Ψ (Φ J) = J :=
    MetricBundle.jets_induction (P := fun J => Ψ (Φ J) = J) (isClosed_eq (by fun_prop)
      continuous_id) (fun J w _ hJ => Subtype.ext ((h1 _ w (hΦ J w hJ)).eq hJ)) J
  refine ⟨.equivOfInverse Φ Ψ h2 fun J => ?_, fun J w => ⟨fun hJ => h2 J ▸ h1 _ w hJ, hΦ J w⟩⟩
  refine MetricBundle.jets_induction (P := fun J => Φ (Ψ J) = J) (isClosed_eq (by fun_prop)
    continuous_id) (fun J w _ hJ => Subtype.ext (MetricBundle.IsJet.eq (w := w) ?_ hJ)) J
  simpa only [h.variation_symm hT] using hΦ _ _ (hΨ J w hJ)

omit hb in
/-- **The square integrable one-forms correspond.** -/
theorem exists_lpEquiv :
    ∃ e : Lp (ImaginaryForm n) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T'.volume,
      ∀ f, e f =ᵐ[T'.volume] fun x => h.variation x (f x) := by
  have key {T T' : MetricFrame I M n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
      {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b} (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
      (hT : T'.volume = T.volume) :
      MemLp (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) ∞ T.volume := by
    have h1 : AEStronglyMeasurable
        (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) T.volume := by
      have h2 : MetricBundle.IsFibreMap F'.forms F.forms (.refl M) fun y =>
          formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := h.isFibreMap_forms
      have h3 := h2.aestronglyMeasurable rfl
        ⟨measurable_id, (Measure.map_id.trans hT).absolutelyContinuous⟩
      rw [hT] at h3
      exact (continuous_const.clm_comp (continuous_id.clm_comp
        continuous_const)).comp_aestronglyMeasurable h3
    exact memLp_top_of_bound h1 1 (ae_of_all _ fun x =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        (h.norm_variation x a).trans_le (one_mul _).ge)
  have hv := hT.volume_eq
  have h' := key h hv
  have h'' := key (h.symm_refl hT) hv.symm
  rw [hv] at h'' ⊢
  refine ⟨.equivOfInverse (fieldMulL _ _ h') (fieldMulL _ _ h'') (fun f => Lp.ext ?_)
    fun f => Lp.ext ?_, fun f => coeFn_fieldMulL h' f⟩
  · filter_upwards [coeFn_fieldMulL h'' (fieldMulL _ _ h' f), coeFn_fieldMulL h' f] with x h1 h2
    exact h1.trans ((congrArg _ h2).trans (h.symm_variation hT x _))
  · filter_upwards [coeFn_fieldMulL h' (fieldMulL _ _ h'' f), coeFn_fieldMulL h'' f] with x h1 h2
    exact h1.trans ((congrArg _ h2).trans (h.variation_symm hT x _))

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
