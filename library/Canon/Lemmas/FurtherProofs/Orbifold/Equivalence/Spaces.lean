/-
Spaces of one-forms under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMapGradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetExtension

/-!
# Spaces of one-forms under equivalences over orbifolds

Let two orbifolds with bundles of quaternion algebras be equivalent, by a homeomorphism and an
isomorphism of the bundles which is an isometry off a compact set.  Then the square integrable
one-forms with imaginary values and those of class `L²_1` correspond.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.variation`: the one-forms with imaginary
  values at a point which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_jetEquiv`: one-forms of class
  `L²_1`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_lpEquiv`: square integrable
  one-forms.
-/

open scoped ENNReal NNReal Quaternion Topology Matrix
open Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm formMap imaginaryEquiv toForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

/-- The covariant derivative of a one-form with imaginary values. -/
theorem norm_gradient_toForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {F : QuaternionBundle T} {w : X → ImaginaryForm n} {x : X}
    (hw : F.imaginaryForms.IsDiffAt w x) :
    ‖F.forms.gradient (fun y => toForm (w y)) x‖ = ‖F.imaginaryForms.gradient w x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  exact (congrArg norm (isParallel_toForm.deriv hw i)).trans (toForm.norm_map _)

namespace IsEquivalence

/-- Fields of linear maps along a map act on square integrable functions. -/
private theorem exists_lpMap {X X' V W : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {ν : Measure X'} {C : ℝ≥0} {j : X' → X} (hj : Measurable j)
    (hν : ν.map j ≤ (C : ℝ≥0∞) • μ) (hC : 1 ≤ C) {L : X' → V →L[ℝ] W}
    (hL : AEStronglyMeasurable L ν) {b : ℝ≥0} (hb : ∀ x, ‖L x‖ ≤ b) :
    ∃ p : Lp V 2 μ →L[ℝ] Lp W 2 ν, ∀ f, p f =ᵐ[ν] fun x => L x (f (j x)) := by
  obtain ⟨p, -, hp⟩ := PropertyP.exists_lpMap (B := fun _ => .id ℝ V) hν hC
    aestronglyMeasurable_const (b := 1) fun _ => ContinuousLinearMap.norm_id_le
  obtain ⟨q, -, hq⟩ := PropertyP.exists_lpMap (μ := ν) (ν := ν) (c := 1) (by simp) le_rfl hL hb
  have hj' := hj.measurePreserving ν
  refine ⟨q ∘L (Lp.compMeasurePreservingₗᵢ ℝ j hj').toContinuousLinearMap ∘L p, fun f => ?_⟩
  filter_upwards [hq (Lp.compMeasurePreservingₗᵢ ℝ j hj' (p f)),
    Lp.coeFn_compMeasurePreserving (p f) hj', hj'.quasiMeasurePreserving.ae (hp f)] with x h1 h2 h3
  exact h1.trans (congrArg (L x) (h2.trans h3))

/-- Changes of one-forms are measurable up to null sets. -/
private theorem aestronglyMeasurable_formMap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {A : X → Matrix (Fin n) (Fin n) ℝ} {U : X → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hA : ∀ i l, AEStronglyMeasurable (fun x => A x i l) μ) (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (fun x => formMap (A x) (U x)) μ := by
  refine ⟨fun x => formMap (Matrix.of fun i l => (hA i l).mk _ x) (hU.mk U x),
    InstantonKnot.stronglyMeasurable_formMap (fun i l => (hA i l).stronglyMeasurable_mk)
      hU.stronglyMeasurable_mk, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun l => (hA i l).ae_eq_mk, hU.ae_eq_mk]
    with x h1 h2
  rw [← h2]
  exact congrArg (formMap · (U x)) (Matrix.ext h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X'}
  (h : F'.IsEquivalence F j U K)
include h

/-- The covariant derivatives of one-forms which correspond, at the regular points. -/
theorem exists_norm_gradient_le [I.Boundaryless] [I'.Boundaryless] [T2Space X'] {B b}
    (hb : F'.IsBundleMap F j U B b) (hB : ∀ x ∉ K, B x = 1) :
    ∃ C : ℝ, ∀ x, lift x ∈ (regular : Set (Cover I' X')) →
      ∀ s, F.forms.IsSmooth s →
        ‖F'.forms.gradient (fun y => formMap (B y) (U y).symm (s (j y))) x‖ ≤
          C * (‖F.forms.gradient s (j x)‖ + ‖s (j x)‖) := by
  obtain ⟨C, hC⟩ := h.isCompact.induction_on (p := fun K => ∃ C : ℝ, ∀ x ∈ K,
      lift x ∈ (regular : Set (Cover I' X')) → ∀ s, F.forms.IsSmooth s →
        ‖F'.forms.gradient (fun y => formMap (B y) (U y).symm (s (j y))) x‖ ≤
          C * (‖F.forms.gradient s (j x)‖ + ‖s (j x)‖))
    ⟨0, fun x hx => hx.elim⟩ (fun _ _ hs ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hs hx)⟩)
    (fun _ _ ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx hr s hs => hx.elim
      (fun hx => (hC x hx hr s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      fun hx => (hC' x hx hr s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩)
    fun x _ => by
      obtain ⟨C, hC⟩ := hb.isFibreMap_forms.exists_norm_gradient_le (h.mem_source x)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun y hy hr s hs => hy hr s (hs.isDiffAt _)⟩
  refine ⟨max C 1, fun x hr s hs => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC x hx hr s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hK := h.isCompact.isClosed.isOpen_compl
    have h1 : (fun y => formMap (B y) (U y).symm (s (j y))) =ᶠ[𝓝 x] s ∘ j := by
      filter_upwards [hK.mem_nhds hx] with y hy
      rw [hB y hy, h.lift_eq hy]
      exact congrArg (fun L : _ →L[ℝ] _ => L (s (j y))) InstantonKnot.formMap_one_id
    have h2 : F'.forms.gradient (fun y => formMap (B y) (U y).symm (s (j y))) x =
        F.forms.gradient s (j x) := PiLp.ext fun i =>
      (MetricBundle.deriv_congr_of_eventuallyEq h1 i).trans (h.isIdentification.forms.deriv_comp
        ⟨h.mem_source x, hK.interior_eq.symm ▸ hx⟩ (hs.isDiffAt _) i)
    rw [h2]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

theorem symm_mul (x : X') (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
  (U x).injective (by simp [h.map_mul])

/-- The one-forms with imaginary values at a point which correspond. -/
def variation [I'.Boundaryless] [T2Space X'] (x : X') : ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  imaginaryEquiv (h.det_matrix_pos x).ne'.isUnit (h.symm_mul x)

theorem toForm_variation [I'.Boundaryless] [T2Space X'] (x : X') (a : ImaginaryForm n) :
    toForm (h.variation x a) = formMap (h.matrix x) (U x).symm (toForm a) :=
  InstantonKnot.toForm_imaginaryEquiv _ _ a

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

/-- The one-forms with imaginary values of class `L²_1` are carried to such one-forms. -/
private theorem exists_jetMap [T2Space X'] [I'.Boundaryless] [I.Boundaryless] {B b}
    (hb : F'.IsBundleMap F j U B b) (hB : ∀ x ∉ K, B x = 1)
    {Y : X' → ImaginaryForm n →L[ℝ] ImaginaryForm n}
    (hY : ∀ x a, toForm (Y x a) = formMap (B x) (U x).symm (toForm a)) :
    ∃ Φ : F.imaginaryForms.jets →L[ℝ] F'.imaginaryForms.jets, ∀ (J : F.imaginaryForms.jets) w,
      F.imaginaryForms.IsJet J.1 w → F'.imaginaryForms.IsJet (Φ J).1 fun x => Y x (w (j x)) := by
  obtain ⟨C₁, h1⟩ := h.exists_norm_gradient_le hb hB
  obtain ⟨C₂, h2⟩ := h.exists_opNorm_formMap_le hb
  obtain ⟨C₃, h3, h4⟩ := h.exists_map_volume_le
  set C : ℝ≥0 := C₃ + C₁.toNNReal + C₂
  have hC₁ : C₁ ≤ C := (Real.le_coe_toNNReal C₁).trans (NNReal.coe_le_coe.2
    ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)))
  have hC₂ : C₂ ≤ C := le_add_of_nonneg_left zero_le
  have hC₃ : C₃ ≤ C := (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have h5 (u : X → ImaginaryForm n) : (fun x => toForm (Y x (u (j x)))) =
      fun x => (formMap (B x) (U x).symm (toForm (u (j x))) : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
    funext fun x => hY x _
  have h6 {u : X → ImaginaryForm n} (hu : F.imaginaryForms.IsSmooth u) :
      F'.imaginaryForms.IsSmooth fun x => Y x (u (j x)) := by
    have h7 : F'.IsConnection fun x => toForm (Y x (u (j x))) := by
      refine ⟨?_, fun x => InstantonKnot.re_toForm _⟩
      rw [h5]
      exact MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_form (A := fun y => toForm (u y))
        (h.mem_source x) ((isConnection_toForm hu).1.isSmoothAt _)
    simpa only [InstantonKnot.imaginaryPart_toForm] using h7.isSmooth_imaginaryPart
  have h7 (x : X') : ‖Y x‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun a => ?_
    refine (toForm.norm_map _).symm.trans_le ((congrArg norm (hY x a)).trans_le
      ((ContinuousLinearMap.le_of_opNorm_le _ ((h2 x).trans (NNReal.coe_le_coe.2 hC₂)) _).trans ?_))
    exact mul_le_mul_of_nonneg_left (toForm.norm_map a).le C.coe_nonneg
  have h8 {u : X → ImaginaryForm n} (hu : F.imaginaryForms.IsSmooth u) : ∀ᵐ x ∂T'.volume,
      ‖F'.imaginaryForms.gradient (fun z => Y z (u (j z))) x‖ ≤
        C * (‖F.imaginaryForms.gradient u (j x)‖ + ‖u (j x)‖) := by
    have h9 := T'.ae_volume_iff (p := fun x => lift x ∈ (regular : Set (Cover I' X')))
    filter_upwards [h9.2 ((measure_eq_zero_iff_ae_notMem.1 T'.volume_cover_compl_regular).mono
      fun y hy => lift_mem_regular_iff.2 (not_not.1 hy))] with x hx
    have h8 := h1 x hx (fun y => toForm (u y)) (isConnection_toForm hu).1
    rw [← h5, norm_gradient_toForm ((h6 hu).isDiffAt x), norm_gradient_toForm (hu.isDiffAt _),
      toForm.norm_map] at h8
    exact h8.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have h9 : T'.volume.map j ≤ (C : ℝ≥0∞) • T.volume :=
    h4.trans (Measure.le_iff'.2 fun s => mul_le_mul_left (ENNReal.coe_le_coe.2 hC₃) _)
  obtain ⟨Φ, -, hΦ⟩ := MetricBundle.exists_jetMap_along h.continuous
    (fun s hs => h.homeomorph.isCompact_preimage.2 hs) h9 (h3.trans hC₃) (fun u hu => h6 hu)
      (.of_forall h7) fun u hu => h8 hu
  exact ⟨Φ, hΦ⟩

/-- **The one-forms of class `L²_1` correspond.** -/
theorem exists_jetEquiv [I.Boundaryless] [I'.Boundaryless] [T2Space X'] : ∃ e :
    F.imaginaryForms.jets ≃L[ℝ]
    F'.imaginaryForms.jets,
    ∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm n), F'.imaginaryForms.IsJet (e J).1
      (fun x => h.variation x (w (j x))) ↔ F.imaginaryForms.IsJet J.1 w := by
  obtain ⟨Φ, hΦ⟩ := h.exists_jetMap h.isBundleMap (fun x hx => h.matrix_eq_one hx)
    (Y := fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) h.toForm_variation
  obtain ⟨Ψ, hΨ⟩ := h.symm.exists_jetMap (h.isBundleMap.symm h.isPositive)
    (fun y hy => by
      rw [h.matrix_eq_one fun hy' => hy ⟨_, hy', h.apply_symm_apply y⟩, inv_one])
    (Y := fun y => ((h.variation (j.symm y)).symm : ImaginaryForm n →L[ℝ] ImaginaryForm n))
    fun y a => InstantonKnot.toForm_imaginaryEquiv_symm _ _ a
  have h1 (J : F'.imaginaryForms.jets) (w : X → ImaginaryForm n)
      (hJ : F'.imaginaryForms.IsJet J.1 fun x => h.variation x (w (j x))) :
      F.imaginaryForms.IsJet (Ψ J).1 w := by
    have h2 (y : X) : (h.variation (j.symm y)).symm (h.variation (j.symm y) (w (j (j.symm y)))) =
        w y := by rw [ContinuousLinearEquiv.symm_apply_apply, h.apply_symm_apply]
    exact (congrArg (F.imaginaryForms.IsJet (Ψ J).1) (funext h2)).mp
      (hΨ J (fun x => h.variation x (w (j x))) hJ)
  have h2 (J : F.imaginaryForms.jets) : Ψ (Φ J) = J :=
    MetricBundle.jets_induction (P := fun J => Ψ (Φ J) = J)
      (isClosed_eq (Ψ.continuous.comp Φ.continuous) continuous_id)
      (fun J w _ hJ => Subtype.ext ((h1 _ w (hΦ J w hJ)).eq hJ)) J
  have h3 (J : F'.imaginaryForms.jets) : Φ (Ψ J) = J :=
    MetricBundle.jets_induction (P := fun J => Φ (Ψ J) = J)
      (isClosed_eq (Φ.continuous.comp Ψ.continuous) continuous_id)
      (fun J w _ hJ => by
        have h4 (x : X') : h.variation x ((h.variation (j.symm (j x))).symm (w (j.symm (j x)))) =
            w x := by rw [h.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact Subtype.ext (((congrArg (F'.imaginaryForms.IsJet (Φ (Ψ J)).1) (funext h4)).mp
          (hΦ _ (fun y => (h.variation (j.symm y)).symm (w (j.symm y))) (hΨ J w hJ))).eq hJ)) J
  exact ⟨.equivOfInverse Φ Ψ h2 h3, fun J w => ⟨fun hJ => h2 J ▸ h1 _ w hJ, hΦ J w⟩⟩

/-- The isomorphisms of the fibres are measurable. -/
theorem aestronglyMeasurable_symm [I.Boundaryless] [I'.Boundaryless] [T2Space X'] :
    AEStronglyMeasurable (fun x => ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) T'.volume :=
  h.isBundleMap.isFibreMap.aestronglyMeasurable h.source_eq h.quasiMeasurePreserving

/-- The derivative is measurable. -/
theorem aestronglyMeasurable_matrix [I.Boundaryless] [I'.Boundaryless] [T2Space X'] (i l : Fin n) :
    AEStronglyMeasurable (fun x => h.matrix x i l) T'.volume := by
  have h1 := h.isBundleMap.isFibreMap_forms.aestronglyMeasurable h.source_eq
    h.quasiMeasurePreserving
  have h2 (x : X') : (formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (PiLp.single 2 l (1 : ℍ[ℝ])) i).re = h.matrix x i l := by
    rw [InstantonKnot.formMap_apply_eq]
    refine (InstantonKnot.re_apply_of_map_mul (h.symm_mul x) _).trans ?_
    rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
    simp
  simp only [← h2]
  exact (Quaternion.continuous_re.comp (PiLp.continuous_apply 2 _ i)).comp_aestronglyMeasurable
    (h1.apply_continuousLinearMap _)

/-- Fields of rotations and the isomorphisms of the fibres act on square integrable one-forms. -/
private theorem exists_lpForms [I.Boundaryless] [I'.Boundaryless] [T2Space X']
    {R : X' → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ x, R x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hRm : ∀ i l, AEStronglyMeasurable (fun x => R x i l) T'.volume) :
    ∃ p : Lp (ImaginaryForm n) 2 T.volume →L[ℝ] Lp (ImaginaryForm n) 2 T'.volume, ∀ f,
      ∀ᵐ x ∂T'.volume, toForm (p f x) =
        formMap (R x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (f (j x))) := by
  obtain ⟨C, hC, hν⟩ := h.exists_map_volume_le
  let L (x : X') : ImaginaryForm n →L[ℝ] ImaginaryForm n := InstantonKnot.imaginaryPart ∘L
    formMap (R x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L toForm.toContinuousLinearMap
  have hL : AEStronglyMeasurable L T'.volume :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).comp_aestronglyMeasurable
      (aestronglyMeasurable_formMap hRm h.aestronglyMeasurable_symm)
  have hL' (x : X') : ‖L x‖ ≤ (√n * (n * (1 * 1))).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
      (InstantonKnot.norm_imaginaryPart_le _).trans ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ (InstantonKnot.norm_formMap_le zero_le_one
      (fun i l => entry_norm_bound_of_unitary (hR x) i l)
        (U x).symm.toLinearIsometry.norm_toContinuousLinearMap_le) _).trans_eq ?_
    exact congrArg (_ * ·) (toForm.norm_map a)
  obtain ⟨p, hp⟩ := exists_lpMap h.continuous.measurable hν hC hL hL'
  refine ⟨p, fun f => (hp f).mono fun x hx => ?_⟩
  have hu : IsUnit (R x).det := (Matrix.isUnit_iff_isUnit_det _).1
    (IsUnit.of_mul_eq_one _ ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hR x)))
  rw [hx]
  exact InstantonKnot.toForm_imaginaryEquiv hu (h.symm_mul x) (f (j x))

/-- **The square integrable one-forms correspond**, also up to rotations of the frames. -/
theorem exists_lpEquiv [I.Boundaryless] [I'.Boundaryless] [T2Space X']
    {R : X' → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ x, R x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hRm : ∀ i l, AEStronglyMeasurable (fun x => R x i l) T'.volume) :
    ∃ e : Lp (ImaginaryForm n) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T'.volume,
      ∀ f : Lp (ImaginaryForm n) 2 T.volume, ∀ᵐ x ∂T'.volume,
        toForm (e f x) = formMap (R x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (f (j x))) := by
  have hR' (x : X') : (R x)ᵀ * R x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hR x)
  have hR'' (x : X') : R x * (R x)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hR x)
  obtain ⟨p, hp⟩ := h.exists_lpForms hR hRm
  obtain ⟨q, hq⟩ := h.symm.exists_lpForms (R := fun y => (R (j.symm y))ᵀ)
    (fun y => (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (hR' _))
    fun i l => (hRm l i).comp_quasiMeasurePreserving h.symm.quasiMeasurePreserving
  refine ⟨.equivOfInverse p q (fun f => Lp.ext ?_) fun f => Lp.ext ?_, hp⟩
  · filter_upwards [hq (p f), h.symm.quasiMeasurePreserving.ae (hp f)] with y h1 h2
    refine toForm.injective ?_
    rw [h1, h2, InstantonKnot.formMap_formMap, hR', h.apply_symm_apply]
    simp
  · filter_upwards [hp (q f), h.quasiMeasurePreserving.ae (hq f)] with x h1 h2
    refine toForm.injective ?_
    rw [h1, h2, InstantonKnot.formMap_formMap, h.symm_apply_apply, hR'']
    simp

end IsEquivalence

end FurtherProofs.Orbifold.QuaternionBundle
