/-
The delta identity of the cut-off parametrix for tuples of forms in parallel frames.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CutOff
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.VolumeIntegral
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Operator

/-!
# The delta identity for tuples of forms

A smooth tuple of forms is read in the frame of one point and in the frame of a chart on the
common part of their domains.  For a cut-off supported there, the parametrix cut off pairs with
the reading of `d + δ` of the tuple to the value of the tuple plus the pairing with the remainder,
integrated against the volume.

## Main definitions

* `Gauge.AxelrodSinger.tupleReading`: the reading of a component.

## Main results

* `Gauge.AxelrodSinger.contDiffOn_tupleReading`, `tupleReading_flatOperator`;
* `Gauge.AxelrodSinger.hasVolumeIntegral_cutKernel`: the delta identity.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {d : ℕ} {Fr : FlatFrames d M} {x₁ c : M}

variable (g o Fr) in
/-- The reading in the frame of the chart at `c` of a component in the frame at `x₁`. -/
def tupleReading (x₁ c : M) (s : ∀ x : M, Fin d → FormsAt 3 x) (i : Fin d)
    (z : EuclideanSpace ℝ (Fin 3)) : FormCoeff.Coeff 3 :=
  (formCharts g o).reading c (fun y => Fr.act x₁ y (s y) i) z

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of the chart at `c` that lie in the domain of the frame at `x₁`. -/
theorem isOpen_tupleReading_domain :
    IsOpen ((extChartAt (𝓡 3) c).target ∩
      (extChartAt (𝓡 3) c).symm ⁻¹' (Fr.nhds x₁ : Set M)) :=
  (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c)
    (Fr.nhds x₁).isOpen

/-- The readings of a smooth tuple are smooth. -/
theorem contDiffOn_tupleReading {s : ∀ x : M, Fin d → FormsAt 3 x} (hs : IsSmoothTuple Fr s)
    (i : Fin d) :
    ContDiffOn ℝ ∞ (tupleReading g o Fr x₁ c s i) ((extChartAt (𝓡 3) c).target ∩
      (extChartAt (𝓡 3) c).symm ⁻¹' (Fr.nhds x₁ : Set M)) := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨t, hst⟩ := (hs.hasSmoothGerm_act hz' i).exists_section g o
  exact (((t.2.2 c).contDiffAt ((isOpen_extChartAt_target c).mem_nhds hz)).congr_of_eventuallyEq
    (HasSmoothGerm.eventually_reading_eq _ hz hst)).contDiffWithinAt

variable [T2Space M]

/-- The reading of `d + δ` of a tuple is the system of the chart on the reading. -/
theorem tupleReading_flatOperator (p : (flatCharts g o Fr).sections) (i : Fin d)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target)
    (hz' : (extChartAt (𝓡 3) c).symm z ∈ Fr.nhds x₁) :
    tupleReading g o Fr x₁ c (flatTuple (flatOperator g o Fr p)) i z =
      (∑ j, operatorSymbol g o c j z
        (fderiv ℝ (tupleReading g o Fr x₁ c (flatTuple p) i) z (EuclideanSpace.single j 1))) +
      operatorZero g o c z (tupleReading g o Fr x₁ c (flatTuple p) i z) := by
  have hs := isSmoothTuple_flatTuple p
  have hd : DifferentiableAt ℝ (tupleReading g o Fr x₁ c (flatTuple p) i) z :=
    ((contDiffOn_tupleReading hs i).differentiableOn (by simp)).differentiableAt
      (isOpen_tupleReading_domain.mem_nhds ⟨hz, hz'⟩)
  have hg := hs.hasSmoothGerm_act hz' i
  refine Eq.trans ?_ ((congrArg (· + _) (Finset.sum_congr rfl fun j _ => by
    simp [FormCoeff.stdBasis])).trans (operator_eq c hd)).symm
  unfold tupleReading
  rw [← hg.reading_totalD hz, ← hg.reading_totalCodiff hz]
  refine Eq.trans ?_ (map_add ((formCharts g o).coord c _) _ _)
  exact congrArg ((formCharts g o).coord c _)
    ((isLocalOperator_totalD.add isLocalOperator_totalCodiff).act_twistOp hs hz' i)

variable [CompactSpace M] {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {V : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The delta identity for tuples.**  For `χ` supported where the frame at `x₁` is defined, the
pairing of the cut-off parametrix with the reading of `d + δ` of a tuple has as integral the value
of the tuple plus the integral against the remainder. -/
theorem hasVolumeIntegral_cutKernel (h : IsHodgeParametrix g o c K R P) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩
      (extChartAt (𝓡 3) c).symm ⁻¹' (Fr.nhds x₁ : Set M))
    (hV : IsOpen V) (hV1 : ∀ z ∈ V, χ z = 1) {z₀ : EuclideanSpace ℝ (Fin 3)} (hz₀ : z₀ ∈ V)
    (p : (flatCharts g o Fr).sections) (a : Fin d → ℝ) (v : FormCoeff.Coeff 3) :
    (∀ i, Integrable fun z => hodgeDensity g o c z *
      ⟪tupleReading g o Fr x₁ c (flatTuple p) i z, cutRemainder g o c χ K R z₀ z v⟫) ∧
    HasVolumeIntegral g o
      ((extChartAt (𝓡 3) c).source.indicator fun y => ∑ i, a i * ((hodgeDensity g o c z₀)⁻¹ *
        ⟪tupleReading g o Fr x₁ c (flatTuple (flatOperator g o Fr p)) i (extChartAt (𝓡 3) c y),
          cutKernel χ K z₀ (extChartAt (𝓡 3) c y) v⟫))
      (∑ i, a i * (⟪tupleReading g o Fr x₁ c (flatTuple p) i z₀, v⟫ +
        (hodgeDensity g o c z₀)⁻¹ * ∫ z, hodgeDensity g o c z *
          ⟪tupleReading g o Fr x₁ c (flatTuple p) i z, cutRemainder g o c χ K R z₀ z v⟫)) := by
  set φ := extChartAt (𝓡 3) c with hφ
  set O := φ.target ∩ φ.symm ⁻¹' (Fr.nhds x₁ : Set M) with hOdef
  set ρ := hodgeDensity g o c with hρdef
  set Z := tupleReading g o Fr x₁ c (flatTuple p)
  set W := tupleReading g o Fr x₁ c (flatTuple (flatOperator g o Fr p))
  have hO : IsOpen O := isOpen_tupleReading_domain
  have hT : tsupport χ ⊆ φ.target := hχT.trans inter_subset_left
  have hρ₀ : ρ z₀ ≠ 0 :=
    ((contDiffOn_hodgeDensity (g := g) (o := o) (c := c)).2 z₀
      (subset_target_of_eq_one hT hV1 hz₀)).ne'
  obtain ⟨ζ, hζ, -, hζO, -, N, hN, hχN, hN1⟩ := DiracSystem.exists_cutoff hχc hO hχT
  have hf : ∀ i, ContDiff ℝ ∞ fun z => ζ z • Z i z := fun i =>
    DiracSystem.contDiff_smul_of_contDiffOn hO hζ hζO
      (contDiffOn_tupleReading (isSmoothTuple_flatTuple p) i)
  have hz₀N : z₀ ∈ N := hχN (subset_tsupport χ (by simp [hV1 z₀ hz₀]))
  have hrem : ∀ i z, ⟪ζ z • Z i z, cutRemainder g o c χ K R z₀ z v⟫ =
      ⟪Z i z, cutRemainder g o c χ K R z₀ z v⟫ := fun i z => by
    by_cases hz : z ∈ tsupport χ
    · rw [hN1 z (hχN hz), one_smul]
    · rw [cutRemainder_eq_zero hz]; simp
  have hsys : ∀ i z, ⟪(∑ j, operatorSymbol g o c j z
      (fderiv ℝ (fun z => ζ z • Z i z) z (EuclideanSpace.single j 1))) +
        operatorZero g o c z (ζ z • Z i z), cutKernel χ K z₀ z v⟫ =
      ⟪W i z, cutKernel χ K z₀ z v⟫ := fun i z => by
    by_cases hz : z ∈ tsupport χ
    · have hev : (fun z => ζ z • Z i z) =ᶠ[𝓝 z] Z i :=
        (hN.eventually_mem (hχN hz)).mono fun w hw => by simp [hN1 w hw]
      rw [hev.fderiv_eq, show ζ z • Z i z = Z i z by simp [hN1 z (hχN hz)],
        ← tupleReading_flatOperator p i (hχT hz).1 (hχT hz).2]
    · simp [cutKernel, image_eq_zero_of_notMem_tsupport hz]
  have hint := fun i => h.integral_inner_system_cutKernel hχ hχc hT hV hV1 hz₀
    (hf i).contDiffOn v
  simp only [hsys, hrem, hN1 z₀ hz₀N, one_smul] at hint
  refine ⟨fun i => (hint i).2.1, ?_⟩
  set f := φ.source.indicator fun y => ∑ i, a i * ((ρ z₀)⁻¹ *
    ⟪W i (φ y), cutKernel χ K z₀ (φ y) v⟫) with hfdef
  set G := fun z => ∑ i, a i * ((ρ z₀)⁻¹ * (ρ z * ⟪W i z, cutKernel χ K z₀ z v⟫)) with hG
  have hGint : Integrable G :=
    integrable_finsetSum _ fun i _ => ((hint i).1.const_mul _).const_mul _
  have hG0 : ∀ z ∉ φ.target, G z = 0 := fun z hz => by
    simp [hG, cutKernel, image_eq_zero_of_notMem_tsupport fun h' => hz (hT h')]
  have hread : EqOn (fun z => f (φ.symm z) * |(positiveFrameInChart g o c z).det|⁻¹) G
      φ.target := fun z hz => by
    simp only [hfdef, indicator_of_mem (φ.map_target hz), φ.right_inv hz, Finset.sum_mul, hG]
    exact Finset.sum_congr rfl fun i _ => by simp only [hρdef, hodgeDensity]; ring
  have hmeas : MeasurableSet φ.target := measurableSet_extChartAt_target (𝓡 3) c
  have h1 := hasVolumeIntegral_of_chart (g := g) (o := o) (f := f) (c := c)
    (K := φ.symm '' tsupport χ)
    ((IsCompact.image_of_continuousOn (show IsCompact (tsupport χ) from hχc)
      ((continuousOn_extChartAt_symm c).mono hT)).isClosed)
    (image_subset_iff.2 fun z hz => φ.map_target (hT hz))
    (fun y hy => by
      by_cases hys : y ∈ φ.source
      · have : φ y ∉ tsupport χ := fun h' => hy ⟨φ y, h', φ.left_inv hys⟩
        simp [hfdef, indicator_of_mem hys, cutKernel, image_eq_zero_of_notMem_tsupport this]
      · exact indicator_of_notMem hys _)
    (hGint.integrableOn.congr_fun hread.symm hmeas)
  convert h1 using 1
  rw [setIntegral_congr_fun hmeas hread, setIntegral_eq_integral_of_forall_compl_eq_zero hG0,
    integral_finsetSum _ fun i _ => ((hint i).1.const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, (hint i).2.2, mul_add (ρ z₀)⁻¹]
  exact congrArg (a i * ·) (congrArg (· + _) (inv_mul_cancel_left₀ hρ₀ _).symm)

end Gauge.AxelrodSinger

end
