/-
Integrals of integrable functions times the volume form over one point.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ContinuousIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PointIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.Pairing

/-!
# Integrals of functions times the volume over one point

The forms of top degree at one point with the coefficient `f` against the Riemannian volume have
the same integrals over configurations, so the integral is a property of `f`.  It is linear in
`f`, and a function which vanishes outside a closed part of one chart and is integrable there has
the integral of that chart, however singular it is.  The pairing of a kernel with a form is the
form whose coefficient is its value on positive orthonormal frames.

## Main definitions

* `Gauge.AxelrodSinger.coefficientForm g o f`: a form with coefficient `f`.
* `Gauge.AxelrodSinger.HasVolumeIntegral g o f r`: the forms with coefficient `f` have integral `r`.

## Main results

* `Gauge.AxelrodSinger.IsVolumeCoefficient.isIntegralOverConfigurations_iff`;
* `Gauge.AxelrodSinger.isVolumeCoefficient_kernelPairing`;
* `Gauge.AxelrodSinger.hasVolumeIntegral_of_chart`;
* `Gauge.AxelrodSinger.HasVolumeIntegral.sub`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Manifold
open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)
open Jacobi.ConfigurationPartition (coordinateSign slotBasis IsTopForm IsLocallyIntegrable)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- A form of top degree at one point with the coefficient `f` against the volume: `f` times the
volume of the frame with its orientation. -/
def coefficientForm (f : M → ℝ) (x : Fin 1 → M)
    (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coordinateSign o (x 0) (x 0) * volumeDensity g o (x 0) * f (x 0) *
    Matrix.det (Matrix.of fun i j => u (0, i) j)

/-- The forms with the coefficient `f` against the volume have integral `r`. -/
def HasVolumeIntegral [T2Space M] [CompactSpace M] (f : M → ℝ) (r : ℝ) : Prop :=
  IsIntegralOverConfigurations o (coefficientForm g o f) r

variable {g o} {f h : M → ℝ} {r s : ℝ}
  {F F' : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}

/-- The sign of a chart is a sign. -/
private theorem coordinateSign_mul_self (c x : M) :
    coordinateSign o c x * coordinateSign o c x = 1 := by
  unfold Jacobi.ConfigurationPartition.coordinateSign Manifold.frameSign
  split_ifs <;> norm_num

/-- The determinant of the frame of a chart at one point. -/
private theorem det_chartFrame (c x : Fin 1 → M) :
    Matrix.det (Matrix.of fun i j => configurationChartFrame c x (0, i) j) =
      (tangentCoordChange (𝓡 3) (c 0) (x 0) (x 0)).det := by
  rw [← Matrix.det_transpose, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The canonical form has its coefficient. -/
theorem isVolumeCoefficient_coefficientForm (f : M → ℝ) :
    IsVolumeCoefficient g o (coefficientForm g o f) f := fun c x hx => by
  rw [Jacobi.ConfigurationPartition.configurationSign_eq, Fin.prod_univ_one, coefficientForm,
    det_chartFrame, Jacobi.ConfigurationPartition.coordinateSign_change o hx
      (mem_extChartAt_source (I := 𝓡 3) x), ← chartJac_mul_volumeDensity hx, chartJac,
    ← sign_mul_self (tangentCoordChange (𝓡 3) c x x).det]
  linear_combination (SignType.sign (tangentCoordChange (𝓡 3) c x x).det : ℝ) *
    (tangentCoordChange (𝓡 3) c x x).det * volumeDensity g o x * f x *
      coordinateSign_mul_self (o := o) x x

omit [IsManifold (𝓡 3) ∞ M] in
/-- The domain of one chart in configurations of one point. -/
private theorem configurationChartDomain_one (c : Fin 1 → M) :
    configurationChartDomain c = {y | y 0 ∈ (extChartAt (𝓡 3) (c 0)).target} := by
  ext y
  exact ⟨fun hy => hy.1 0, fun hy => ⟨fun v => by rw [Subsingleton.elim v 0]; exact hy,
    Function.injective_of_subsingleton _⟩⟩

/-- The integrand of a form with coefficient `f`. -/
theorem IsVolumeCoefficient.weightedIntegrand_eq (hF : IsVolumeCoefficient g o F f)
    (w : M → M → ℝ) {c : Fin 1 → M} {y : Fin 1 → EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ configurationChartDomain c) :
    weightedIntegrand o F w c y = w (c 0) ((extChartAt (𝓡 3) (c 0)).symm (y 0)) *
      (f ((extChartAt (𝓡 3) (c 0)).symm (y 0)) *
        |(positiveFrameInChart g o (c 0) (y 0)).det|⁻¹) := by
  have hz : y 0 ∈ (extChartAt (𝓡 3) (c 0)).target := hy.1 0
  have hc : c = fun _ => c 0 := funext fun v => by rw [Subsingleton.elim v 0]
  have hp : (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
      fun _ => (extChartAt (𝓡 3) (c 0)).symm (y 0) := funext fun v => by rw [Subsingleton.elim v 0]
  have h := hF (c 0) _ ((extChartAt (𝓡 3) (c 0)).map_target hz)
  rw [(extChartAt (𝓡 3) (c 0)).right_inv hz, ← hc, ← hp] at h
  rw [weightedIntegrand, Fin.prod_univ_one, mul_assoc, h]

section Integral

variable [T2Space M] [CompactSpace M]

/-- Two forms with equal coefficients have the same integrals. -/
private theorem IsVolumeCoefficient.transfer (hF : IsVolumeCoefficient g o F f)
    (hF' : IsVolumeCoefficient g o F' f) (hr : IsIntegralOverConfigurations o F r) :
    IsIntegralOverConfigurations o F' r := by
  intro ρ hρ
  obtain ⟨hi, hs⟩ := hr ρ hρ
  have hm : ∀ c : Fin 1 → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (Jacobi.ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have he : ∀ c : Fin 1 → M, EqOn (weightedIntegrand o F (fun a b => ρ a b) c)
      (weightedIntegrand o F' (fun a b => ρ a b) c) (configurationChartDomain c) := fun c y hy => by
    rw [hF.weightedIntegrand_eq _ hy, hF'.weightedIntegrand_eq _ hy]
  exact ⟨fun c => (hi c).congr_fun (he c) (hm c),
    (finsum_congr fun c => setIntegral_congr_fun (hm c) (he c).symm).trans hs⟩

/-- **The integral of a form only depends on its coefficient against the volume.** -/
theorem IsVolumeCoefficient.isIntegralOverConfigurations_iff (hF : IsVolumeCoefficient g o F f) :
    IsIntegralOverConfigurations o F r ↔ HasVolumeIntegral g o f r :=
  ⟨hF.transfer (isVolumeCoefficient_coefficientForm f),
    (isVolumeCoefficient_coefficientForm f).transfer hF⟩

/-- A continuous function has the integral against the volume. -/
theorem hasVolumeIntegral_of_continuous (hf : Continuous f) :
    HasVolumeIntegral g o f (volumeIntegral g o f) :=
  (isVolumeCoefficient_coefficientForm f).isIntegralOverConfigurations hf

/-- The integral is unique. -/
theorem HasVolumeIntegral.unique (hr : HasVolumeIntegral g o f r)
    (hs : HasVolumeIntegral g o f s) : r = s := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  exact (hr ρ hρ).2.symm.trans (hs ρ hρ).2

/-- **The difference of two functions has the difference of the integrals.** -/
theorem HasVolumeIntegral.sub (hr : HasVolumeIntegral g o f r) (hs : HasVolumeIntegral g o h s) :
    HasVolumeIntegral g o (fun x => f x - h x) (r - s) := by
  classical
  intro ρ hρ
  obtain ⟨hi, hsum⟩ := hr ρ hρ
  obtain ⟨hi', hsum'⟩ := hs ρ hρ
  have he : ∀ c : Fin 1 → M, ∀ y,
      weightedIntegrand o (coefficientForm g o fun x => f x - h x) (fun a b => ρ a b) c y =
        weightedIntegrand o (coefficientForm g o f) (fun a b => ρ a b) c y -
          weightedIntegrand o (coefficientForm g o h) (fun a b => ρ a b) c y := fun c y => by
    simp only [weightedIntegrand, coefficientForm]
    ring
  refine ⟨fun c => ?_, ?_⟩
  · rw [funext (he c)]
    exact (hi c).sub (hi' c)
  · have hfin : {i : M | (Function.support (ρ i)).Nonempty}.Finite :=
      ρ.locallyFinite.finite_nonempty_of_compact
    have hsupp : ∀ F : (Fin 1 → M) → (Fin 1 × Fin 3 → E₃) → ℝ,
        (Function.support fun c : Fin 1 → M => ∫ y in configurationChartDomain c,
          weightedIntegrand o F (fun a b => ρ a b) c y).Finite := fun F => by
      refine (hfin.image fun i (_ : Fin 1) => i).subset fun c hc =>
        ⟨c 0, ?_, funext fun v => by rw [Subsingleton.elim v 0]⟩
      by_contra hne
      refine hc ?_
      have h0 : ∀ z, ρ (c 0) z = 0 := fun z => by_contra fun hz => hne ⟨z, hz⟩
      refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
      simp [weightedIntegrand, h0]
    rw [← hsum, ← hsum', ← finsum_sub_distrib (hsupp _) (hsupp _)]
    refine finsum_congr fun c => ?_
    rw [funext (he c)]
    exact integral_sub (hi c) (hi' c)

omit [T2Space M] [CompactSpace M] in
/-- The difference of two forms has the difference of the coefficients. -/
theorem IsVolumeCoefficient.sub (hF : IsVolumeCoefficient g o F f)
    (hF' : IsVolumeCoefficient g o F' h) :
    IsVolumeCoefficient g o (fun x u => F x u - F' x u) fun x => f x - h x := fun c x hx => by
  rw [mul_sub, hF c x hx, hF' c x hx]
  ring

omit [T2Space M] [CompactSpace M] in
/-- The canonical form changes between charts by the Jacobian determinant. -/
private theorem isTopForm_coefficientForm (f : M → ℝ) : IsTopForm (coefficientForm g o f) := by
  intro c d x hc hd
  have h : tangentCoordChange (𝓡 3) (c 0) (x 0) (x 0) =
      (tangentCoordChange (𝓡 3) (d 0) (x 0) (x 0)).comp
        (tangentCoordChange (𝓡 3) (c 0) (d 0) (x 0)) := by
    ext v : 1
    exact (tangentCoordChange_comp (I := 𝓡 3)
      ⟨⟨hc 0, hd 0⟩, mem_extChartAt_source (I := 𝓡 3) (x 0)⟩).symm
  rw [Fin.prod_univ_one, coefficientForm, coefficientForm, det_chartFrame, det_chartFrame, h,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det]
  ring

omit [T2Space M] [CompactSpace M] in
/-- The sign of a chart is continuous along the coordinates of its points. -/
private theorem continuousOn_coordinateSign (d : M) :
    ContinuousOn (fun z => coordinateSign o d ((extChartAt (𝓡 3) d).symm z))
      (extChartAt (𝓡 3) d).target := fun z hz => by
  have hev := ((continuousOn_extChartAt_symm d).continuousAt
    ((isOpen_extChartAt_target d).mem_nhds hz)).eventually
      (Jacobi.ConfigurationPartition.coordinateSign_eventuallyEq o
        ((extChartAt (𝓡 3) d).map_target hz))
  exact ((continuousAt_const (y := coordinateSign o d ((extChartAt (𝓡 3) d).symm z))).congr
    (hev.mono fun w hw => hw.symm)).continuousWithinAt

omit [T2Space M] [CompactSpace M] in
/-- A coefficient integrable in one chart is integrable in another on their common part. -/
private theorem integrableOn_chart_change {c : M} (d : M)
    (hint : IntegrableOn (fun z => f ((extChartAt (𝓡 3) c).symm z) *
      |(positiveFrameInChart g o c z).det|⁻¹) (extChartAt (𝓡 3) c).target) :
    IntegrableOn (fun z => coordinateSign o d ((extChartAt (𝓡 3) d).symm z) *
        (f ((extChartAt (𝓡 3) d).symm z) * |(positiveFrameInChart g o d z).det|⁻¹))
      ((extChartAt (𝓡 3) d).target ∩
        (extChartAt (𝓡 3) d).symm ⁻¹' (extChartAt (𝓡 3) c).source) := by
  set φ := extChartAt (𝓡 3) c
  set ψ := extChartAt (𝓡 3) d
  set O := ψ.target ∩ ψ.symm ⁻¹' φ.source
  have hO : IsOpen O := (continuousOn_extChartAt_symm d).isOpen_inter_preimage
    (isOpen_extChartAt_target d) (isOpen_extChartAt_source c)
  have hder : ∀ z ∈ O, HasFDerivWithinAt (φ ∘ ψ.symm)
      (tangentCoordChange (𝓡 3) d c (ψ.symm z)) O z := fun z hz => by
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := d) (y := c) (z := ψ.symm z)
      ⟨ψ.map_target hz.1, hz.2⟩
    rw [ψ.right_inv hz.1] at h
    exact h.mono fun w _ => by rw [ModelWithCorners.range_eq_univ]; exact mem_univ w
  have hinj : InjOn (φ ∘ ψ.symm) O := φ.injOn.comp (ψ.symm.injOn.mono inter_subset_left)
    fun z hz => hz.2
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hO.measurableSet
    hder hinj _).1 (hint.mono_set (image_subset_iff.2 fun z hz => φ.map_source hz.2))
  have h2 : IntegrableOn (fun z => f (ψ.symm z) * |(positiveFrameInChart g o d z).det|⁻¹) O := by
    refine h1.congr_fun (fun z hz => ?_) hO.measurableSet
    set x := ψ.symm z with hx
    have hxd : x ∈ ψ.source := ψ.map_target hz.1
    have hcomp : tangentCoordChange (𝓡 3) d x x =
        (tangentCoordChange (𝓡 3) c x x).comp (tangentCoordChange (𝓡 3) d c x) := by
      ext v : 1
      exact (tangentCoordChange_comp (I := 𝓡 3)
        ⟨⟨hxd, hz.2⟩, mem_extChartAt_source (I := 𝓡 3) x⟩).symm
    have hd : |(positiveFrameInChart g o d z).det|⁻¹ =
        chartJac (𝓡 3) d x * volumeDensity g o x := by
      rw [chartJac_mul_volumeDensity hxd, hx, ψ.right_inv hz.1]
    show |_| • (f (φ.symm (φ x)) * |(positiveFrameInChart g o c (φ x)).det|⁻¹) = _
    rw [φ.left_inv hz.2, ← chartJac_mul_volumeDensity hz.2, hd, chartJac, chartJac, hcomp,
      smul_eq_mul]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      abs_mul]
    ring
  refine Integrable.bdd_mul (c := 1) h2
    (((continuousOn_coordinateSign d).mono inter_subset_left).aestronglyMeasurable
      hO.measurableSet) (Eventually.of_forall fun z => ?_)
  unfold Jacobi.ConfigurationPartition.coordinateSign
  exact Jacobi.ConfigurationPartition.abs_frameSign_le _ _

/-- **A function vanishing outside a closed part of a chart and integrable in the chart has the
integral of that chart.** -/
theorem hasVolumeIntegral_of_chart {c : M} {K : Set M} (hK : IsClosed K)
    (hKc : K ⊆ (extChartAt (𝓡 3) c).source) (h0 : ∀ x ∉ K, f x = 0)
    (hint : IntegrableOn (fun z => f ((extChartAt (𝓡 3) c).symm z) *
      |(positiveFrameInChart g o c z).det|⁻¹) (extChartAt (𝓡 3) c).target) :
    HasVolumeIntegral g o f (∫ z in (extChartAt (𝓡 3) c).target,
      f ((extChartAt (𝓡 3) c).symm z) * |(positiveFrameInChart g o c z).det|⁻¹) := by
  set F := coefficientForm g o f
  have hzero : ∀ x u, x 0 ∉ K → F x u = 0 := fun x u hx => by
    simp [F, coefficientForm, h0 _ hx]
  have hloc : IsLocallyIntegrable F := by
    intro d y₀ hy₀
    let e := MeasurableEquiv.funUnique (Fin 1) E₃
    have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) E₃
    set ψ := extChartAt (𝓡 3) (d 0)
    have hx₀ : ψ.symm (y₀ 0) ∈ K ∨ ψ.symm (y₀ 0) ∉ K := em _
    have key : ∀ W : Set M, IsOpen W → ψ.symm (y₀ 0) ∈ W →
        IntegrableOn (fun z => coordinateSign o (d 0) (ψ.symm z) *
          (f (ψ.symm z) * |(positiveFrameInChart g o (d 0) z).det|⁻¹))
          (ψ.target ∩ ψ.symm ⁻¹' W) →
        ∃ U ∈ 𝓝 y₀, IntegrableOn (fun y => F (fun v => (extChartAt (𝓡 3) (d v)).symm (y v))
          (configurationChartFrame d fun v => (extChartAt (𝓡 3) (d v)).symm (y v)))
          (U ∩ configurationChartDomain d) := by
      intro W hW hmem hi
      have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' W) :=
        (continuousOn_extChartAt_symm (d 0)).isOpen_inter_preimage
          (isOpen_extChartAt_target (d 0)) hW
      have hU : IsOpen {y : Fin 1 → E₃ | y 0 ∈ ψ.target ∩ ψ.symm ⁻¹' W} :=
        hO.preimage (continuous_apply 0)
      refine ⟨_, hU.mem_nhds ⟨hy₀ 0, hmem⟩, ?_⟩
      rw [configurationChartDomain_one, inter_eq_left.2 fun y hy => hy.1]
      refine ((he.integrableOn_comp_preimage e.measurableEmbedding).2 hi).congr_fun
        (fun y hy => ?_) hU.measurableSet
      set x := ψ.symm (y 0)
      have hc : d = fun _ => d 0 := funext fun v => by rw [Subsingleton.elim v 0]
      have hp : (fun v => (extChartAt (𝓡 3) (d v)).symm (y v)) = fun _ => x :=
        funext fun v => by rw [Subsingleton.elim v 0]
      have hx : x ∈ ψ.source := ψ.map_target hy.1
      have hval := isVolumeCoefficient_coefficientForm (g := g) (o := o) f (d 0) x hx
      have hr : extChartAt (𝓡 3) (d 0) x = y 0 := ψ.right_inv hy.1
      rw [Jacobi.ConfigurationPartition.configurationSign_eq, Fin.prod_univ_one, hr] at hval
      show coordinateSign o (d 0) x * (f x * |(positiveFrameInChart g o (d 0) (y 0)).det|⁻¹) = _
      rw [← hval, hp, ← hc, ← mul_assoc, coordinateSign_mul_self, one_mul]
    rcases hx₀ with hx | hx
    · exact key _ (isOpen_extChartAt_source c) (hKc hx) (integrableOn_chart_change (d 0) hint)
    · refine key _ hK.isOpen_compl hx (integrableOn_zero.congr_fun (fun z hz => ?_)
        ((continuousOn_extChartAt_symm (d 0)).isOpen_inter_preimage
          (isOpen_extChartAt_target (d 0)) hK.isOpen_compl).measurableSet)
      rw [h0 _ hz.2, zero_mul, mul_zero]
  obtain ⟨r₀, hr₀, -⟩ := Jacobi.ConfigurationPartition.existsUnique_isIntegralOverConfigurations o
    (isTopForm_coefficientForm (g := g) (o := o) f) hloc
  have hr := (integral_chart_of_isIntegralOverConfigurations hr₀ hK
    (by rwa [extChartAt_source] at hKc) hzero).2
  have hcongr : ∫ z in (extChartAt (𝓡 3) c).target, pointReading o c F z =
      ∫ z in (extChartAt (𝓡 3) c).target,
        f ((extChartAt (𝓡 3) c).symm z) * |(positiveFrameInChart g o c z).det|⁻¹ := by
    refine setIntegral_congr_fun (isOpen_extChartAt_target c).measurableSet fun z hz => ?_
    have h := isVolumeCoefficient_coefficientForm (g := g) (o := o) f c _
      ((extChartAt (𝓡 3) c).map_target hz)
    rwa [(extChartAt (𝓡 3) c).right_inv hz] at h
  rw [← hcongr, hr]
  exact hr₀

end Integral

section Pairing

/-- The sign of a chart is that of the determinant of the positive orthonormal frame in it. -/
theorem coordinateSign_mul_sign_det_positiveFrameInChart {c x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    coordinateSign o c x *
      SignType.sign (positiveFrameInChart g o c (extChartAt (𝓡 3) c x)).det = 1 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ E₃)
  let T : E₃ →L[ℝ] E₃ := tangentCoordChange (𝓡 3) c x x
  let C : E₃ →L[ℝ] E₃ := positiveFrameInChart g o c (extChartAt (𝓡 3) c x)
  obtain ⟨b, hb, -, ho⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
  let b₀ : Basis (Fin (finrank ℝ E₃)) ℝ (TangentSpace (𝓡 3) x) := slotBasis
  have hne : LinearMap.det (T.comp C).toLinearMap ≠ 0 := by
    have hC := (contDiffOn_det_positiveFrameInChart (g := g) (o := o) c).2 _
      ((extChartAt (𝓡 3) c).map_source hx)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_ne_zero (det_tangentCoordChange_ne_zero (𝓡 3) hx) hC
  have h := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 3) x) (o.toFun x) b₀
    ((T.comp C : E₃ →L[ℝ] E₃) : E₃ →ₗ[ℝ] E₃) hne
  have hcoe : (⇑((T.comp C : E₃ →L[ℝ] E₃) : E₃ →ₗ[ℝ] E₃) ∘ ⇑b₀ :
      Fin (finrank ℝ E₃) → TangentSpace (𝓡 3) x) =
      ⇑(b.reindex (finCongr finrank_euclideanSpace_fin.symm)) := funext fun i => by
    have h1 := hb (Fin.cast finrank_euclideanSpace_fin i)
    rw [positiveFrameMap_eq hx] at h1
    simp only [b₀, Basis.reindex_apply]
    refine Eq.trans ?_ (h1.trans (congrArg b (by ext; simp)))
    exact congrArg (fun a : E₃ => (T (C a) : E₃))
      ((Jacobi.ConfigurationPartition.slotBasis_apply i).trans (by simp [FormCoeff.stdBasis]))
  have hone : frameSign (o.toFun x) ⇑(b.reindex (finCongr finrank_euclideanSpace_fin.symm)) = 1 :=
    by rw [frameSign, if_pos ⟨_, rfl, ho⟩]
  have h' := (congrArg (frameSign (o.toFun x)) hcoe).symm.trans h
  rw [hone] at h'
  have hdet : LinearMap.det (T.comp C).toLinearMap = T.det * C.det := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine Eq.trans ?_ h'.symm
  show _ = (SignType.sign (LinearMap.det (M := E₃) (T.comp C).toLinearMap) : ℝ) * _
  rw [hdet, sign_mul, SignType.coe_mul, Jacobi.ConfigurationPartition.coordinateSign_eq o hx]
  exact mul_right_comm _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M} {k : ℕ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}

/-- **The pairing has as coefficient its value on positive orthonormal frames.** -/
theorem isVolumeCoefficient_kernelPairing {p : P.E} {q : M → P.E} {ξ : E}
    {v : Fin k → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ c x, x ∈ (extChartAt (𝓡 3) c).source → kernelPairing L ψ p (q x) ξ v
      (fun i => positiveFrameMap g o c x (EuclideanSpace.single i 1)) = f x) :
    IsVolumeCoefficient g o
      (fun y u => kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i)) f := by
  intro c x hx
  rw [Jacobi.ConfigurationPartition.configurationSign_eq, Fin.prod_univ_one]
  let T : E₃ →L[ℝ] E₃ := tangentCoordChange (𝓡 3) c x x
  let C : E₃ →L[ℝ] E₃ := positiveFrameInChart g o c (extChartAt (𝓡 3) c x)
  set P₀ := kernelPairing L ψ p (q x) ξ v fun i => EuclideanSpace.single i (1 : ℝ)
  have hval : kernelPairing L ψ p (q x) ξ v
      (fun i => configurationChartFrame (fun _ : Fin 1 => c) (fun _ => x) (0, i)) = T.det * P₀ :=
    kernelPairing_map_frame L ψ p (q x) ξ v _ T.toLinearMap
  have hfx : f x = T.det * C.det * P₀ := by
    rw [← hf c x hx, positiveFrameMap_eq hx, ContinuousLinearMap.det, ContinuousLinearMap.det,
      ← LinearMap.det_comp]
    exact kernelPairing_map_frame L ψ p (q x) ξ v _ (T.toLinearMap.comp C.toLinearMap)
  show coordinateSign o c x * kernelPairing L ψ p (q x) ξ v _ = _
  rw [hval, hfx]
  have hC : C.det ≠ 0 := (contDiffOn_det_positiveFrameInChart (g := g) (o := o) c).2 _
    ((extChartAt (𝓡 3) c).map_source hx)
  have hs : coordinateSign o c x * (SignType.sign C.det : ℝ) = 1 :=
    coordinateSign_mul_sign_det_positiveFrameInChart hx
  have hC' : C.det * |C.det|⁻¹ = SignType.sign C.det := by
    rw [← div_eq_mul_inv, div_eq_iff (abs_ne_zero.2 hC), sign_mul_abs]
  have hs' : (SignType.sign C.det : ℝ) = coordinateSign o c x := by
    linear_combination coordinateSign o c x * hs -
      (SignType.sign C.det : ℝ) * coordinateSign_mul_self (o := o) c x
  show coordinateSign o c x * (T.det * P₀) = T.det * C.det * P₀ * |C.det|⁻¹
  rw [mul_right_comm _ P₀, mul_assoc T.det, hC', hs']
  ring

end Pairing

end Gauge.AxelrodSinger

end
