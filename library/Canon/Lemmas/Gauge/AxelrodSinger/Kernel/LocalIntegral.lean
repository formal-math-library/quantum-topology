/-
The integral identity of a local propagator kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.FramesAt
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartTuple
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CorrectionIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.DiracTuple
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.FlatPairing
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelDifference
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SingularIntegral

/-!
# The integral identity of a local kernel

The cut-off parametrix inverts `d + δ` up to the pairing with its remainder, and the correction is
the solution of `d + δ` with the remainder as its right-hand side.  By the symmetry of `d + δ`
the pairing of the difference with `Δ φ` therefore has the integral `d* φ`.

## Main results

* `Gauge.AxelrodSinger.tupleReading_chartTuple`: the reading of a tuple given in a chart.
* `Gauge.AxelrodSinger.volumeIntegral_correctionSection`: the integral of the correction.
* `Gauge.AxelrodSinger.isIntegralOverConfigurations_localKernel`: the identity.
-/

open MulOpposite Module Set Filter MeasureTheory Manifold FormCoeff Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {c x₁ : M}

section Reading

variable {d : ℕ} {Fr : FlatFrames d M}

/-- The family of a sum of sections. -/
theorem flatTuple_finsetSum {ι : Type*} (S : Finset ι)
    (p : ι → (flatCharts g o Fr).sections) :
    flatTuple (∑ i ∈ S, p i) = ∑ i ∈ S, flatTuple (p i) :=
  map_sum (⟨⟨flatTuple, rfl⟩, fun _ _ => rfl⟩ :
    (flatCharts g o Fr).sections →+ ∀ x : M, Fin d → FormsAt 3 x) p S

/-- The reading of a combination of families. -/
theorem tupleReading_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → ℝ)
    (T : ι → κ → ∀ x : M, Fin d → FormsAt 3 x) (a : Fin d) (z : EuclideanSpace ℝ (Fin 3)) :
    tupleReading g o Fr x₁ c (∑ i, ∑ j, r i j • T i j) a z =
      ∑ i, ∑ j, r i j • tupleReading g o Fr x₁ c (T i j) a z := by
  simp only [tupleReading, DiracSystem.SectionCharts.reading, Finset.sum_apply, Pi.smul_apply,
    map_sum, map_smul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A combination of families vanishes where they all do. -/
theorem sum_smul_apply_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι → κ → ℝ)
    (T : ι → κ → ∀ x : M, Fin d → FormsAt 3 x) {y : M} (h : ∀ i j, T i j y = 0) :
    (∑ i, ∑ j, r i j • T i j) y = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, h, smul_zero, Finset.sum_const_zero]

/-- A tuple given in a chart and a frame has the given reading there. -/
theorem tupleReading_chartTuple (f : EuclideanSpace ℝ (Fin 3) → Fin d → FormCoeff.Coeff 3)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target)
    (hz₁ : (extChartAt (𝓡 3) c).symm z ∈ Fr.nhds x₁) (a : Fin d) :
    tupleReading g o Fr x₁ c (chartTuple g o Fr c x₁ f) a z = f z a := by
  have hc := (extChartAt (𝓡 3) c).map_target hz
  simp only [tupleReading, DiracSystem.SectionCharts.reading]
  rw [chartTuple, if_pos hc, Fr.act_unact hz₁, (extChartAt (𝓡 3) c).right_inv hz]
  exact (formCharts g o).coord_vector c _ hc _

end Reading

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {F : AdjointFrames Θ B}

/-- The inner product in orthonormal coordinates. -/
theorem AdjointFrames.sum_coordinate_mul_coordinate (ξ η : E) :
    ∑ i, F.coordinate i ξ * F.coordinate i η = B η ξ := by
  conv_rhs => rw [← F.basis.sum_repr ξ]
  simp only [map_sum, map_smul, F.apply_eq_coordinate, smul_eq_mul]
  rfl

variable [T2Space M] [CompactSpace M]
  {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {P₀ : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {V₀ : Set (EuclideanSpace ℝ (Fin 3))}
  {u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections}

omit [FiniteDimensional ℝ E] [CompactSpace M] in
/-- `d + δ` of the correction is a combination of the remainders. -/
theorem flatTuple_flatOperator_correctionSection {x : M}
    (hu : ∀ a S, flatTuple (flatOperator g o F.flatFrames (u (extChartAt (𝓡 3) c x) a S)) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    flatTuple (flatOperator g o F.flatFrames (correctionSection F c u x ξ v)) =
      ∑ a, ∑ S, (B ξ (F.basis a) *
          vecProd (fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) S) •
        chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
          (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
            cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1)
          else 0 := by
  simp only [correctionSection, map_sum, map_smul, ← hu, flatTuple_finsetSum]
  rfl

omit [CompactSpace M] in
/-- The reading of `d + δ` of the correction is the remainder at the products. -/
theorem tupleReading_flatOperator_correctionSection {x : M}
    (hu : ∀ a S, flatTuple (flatOperator g o F.flatFrames (u (extChartAt (𝓡 3) c x) a S)) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (hz₁ : (extChartAt (𝓡 3) c).symm z ∈ F.dom x₁)
    (i : Fin (finrank ℝ E)) :
    tupleReading g o F.flatFrames x₁ c
        (flatTuple (flatOperator g o F.flatFrames (correctionSection F c u x ξ v))) i z =
      F.coordinate i ξ • (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
        cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
          (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) := by
  set vp := vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j) with hvp
  have hdecomp : ∑ S, vp S • (EuclideanSpace.single S (1 : ℝ)) = vp := PiLp.ext fun S => by
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  rw [flatTuple_flatOperator_correctionSection hu, tupleReading_sum_smul]
  simp only [tupleReading_chartTuple (Fr := F.flatFrames) (x₁ := x₁) _ hz hz₁, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  conv_rhs => rw [← hdecomp, map_sum]
  simp only [if_true, map_smul, Finset.smul_sum, smul_smul, F.apply_eq_coordinate, ← hvp]
  exact Finset.sum_congr rfl fun S _ => congrArg (· • _) (by ring)

/-- **The integral of the correction.**  If `d + δ` of the sections are the remainder at `x`,
their pairing with `d + δ` of a section is the pairing of the section with the remainder. -/
theorem volumeIntegral_correctionSection (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    {x : M}
    (hu : ∀ a S, flatTuple (flatOperator g o F.flatFrames (u (extChartAt (𝓡 3) c x) a S)) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (p : (flatCharts g o F.flatFrames).sections)
    (hint : ∀ i, Integrable fun z => hodgeDensity g o c z *
      ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
        cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
          (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) :
    volumeIntegral g o (flatInner g o (flatTuple (correctionSection F c u x ξ v))
        (flatTuple (flatOperator g o F.flatFrames p))) =
      ∑ i, F.coordinate i ξ * ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ *
        ∫ z, hodgeDensity g o c z * ⟪tupleReading g o F.flatFrames x₁ c (flatTuple p) i z,
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
            (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫) := by
  rw [← volumeIntegral_flatInner_flatOperator, volumeIntegral_flatInner_eq_integral _ p
    (C := tsupport χ) hχc
    (f := fun i z => F.coordinate i ξ • (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
      cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z
        (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))) hχT ?_
    (fun z hz i => tupleReading_flatOperator_correctionSection hu ξ v (hχT hz).1 (hχT hz).2 i)
    fun z hz i => by simp [cutRemainder_eq_zero hz]]
  · simp only [real_inner_smul_left, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [real_inner_comm]
      ring
    · intro i _
      refine (((hint i).const_mul (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹).const_mul
        (F.coordinate i ξ)).congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [real_inner_comm]
      ring
  · intro y hy
    rw [flatTuple_flatOperator_correctionSection hu]
    refine sum_smul_apply_eq_zero _ _ fun a S => chartTuple_eq_zero fun hys => funext fun i => ?_
    have hz : extChartAt (𝓡 3) c y ∉ tsupport χ :=
      fun h => hy ⟨_, h, (extChartAt (𝓡 3) c).left_inv hys⟩
    rw [cutRemainder_eq_zero hz]
    simp

/-- **The integral identity of the local kernel** at a point of the section: the cut-off
parametrix less the correction pairs with `Δ φ` to `d* φ`. -/
theorem isIntegralOverConfigurations_localKernel [T2Space G] [CompactSpace G]
    (h : IsHodgeParametrix g o c K R P₀)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτo : IsOrthonormalFraming g o τ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    (hV : IsOpen V₀) (hV1 : ∀ z ∈ V₀, χ z = 1) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (hxV : extChartAt (𝓡 3) c x ∈ V₀)
    (hu : ∀ a S, flatTuple (flatOperator g o F.flatFrames (u (extChartAt (𝓡 3) c x) a S)) =
      chartTuple g o F.flatFrames c x₁ fun z i => if i = a then
        (hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          cutRemainder g o c χ K R (extChartAt (𝓡 3) c x) z (EuclideanSpace.single S 1) else 0)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : M → P.E} (hσ : ∀ x, P.proj (σ x) = x) (hσx : σ x = F.sec x₁ x) {ξ : E}
    (hLb : ∀ (b : G) (q : P.E) (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L (σ x) (op b • q) u ξ ζ = L (σ x) q u ξ (LieGroup.adjoint I G b ζ))
    (hL : ∀ y ∈ (extChartAt (𝓡 3) c).source, y ∈ F.dom x₁ →
      ∀ i (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        L (σ x) (F.sec x₁ y) u ξ (F.basis i) = χ (extChartAt (𝓡 3) c y) *
          (F.coordinate i ξ * chartPairForm c (parametrixForm g o c K) (x, y) u))
    (hL0 : ∀ q, P.proj q ∉ (extChartAt (𝓡 3) c).symm '' tsupport χ → L (σ x) q = 0)
    {k : ℕ} {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hψ : IsAdjointForm Θ ψ) (hΔ : IsTwistedLaplacian Θ g o φ ψ)
    (hη : IsTwistedCodiff Θ g o φ η) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    Jacobi.Diagram.IsIntegralOverConfigurations o
      (fun (y : Fin 1 → M) (u' : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
        kernelPairing (fun a b => L a b - correctionKernel F τ c u σ (fun y => F.sec y y) a b) ψ
          (σ x) (F.sec (y 0) (y 0)) ξ v fun i => u' (0, i))
      (B (η (σ x) v) ξ) := by
  set φc := extChartAt (𝓡 3) c
  obtain ⟨p, w, hw, hpw, hpη⟩ := F.exists_flatOperator_eq_toTuple hφ hψ hΔ hη
  set z₀ := φc x
  set vp := vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j) with hvp
  have hs := isVolumeCoefficient_singular (g := g) (o := o) F hx hχT hLb hL hL0 hψ.1 v
  obtain ⟨hint, hsi⟩ := hasVolumeIntegral_cutKernel (Fr := F.flatFrames) (x₁ := x₁) h hχ hχc hχT
    hV hV1 hxV p (fun i => F.coordinate i ξ) vp
  rw [hpw, hw] at hsi
  have hc := isVolumeCoefficient_kernelPairing_correctionKernel (F := F) (c := c) (u := u) hτo hσ
    (σ' := fun y => F.sec y y) (fun _ => rfl) hw x ξ v
  have hci := hasVolumeIntegral_of_continuous (g := g) (o := o)
    (continuous_flatInner (correctionSection F c u x ξ v) w)
  have hval : volumeIntegral g o
      (flatInner g o (flatTuple (correctionSection F c u x ξ v)) (flatTuple w)) = _ :=
    (congrArg (fun w' => volumeIntegral g o
      (flatInner g o (flatTuple (correctionSection F c u x ξ v)) (flatTuple w'))) hpw.symm).trans
      (volumeIntegral_correctionSection hχc hχT hu ξ v p hint)
  rw [hval] at hci
  refine Eq.subst (motive := fun f => Jacobi.Diagram.IsIntegralOverConfigurations o f _)
    (funext fun y => funext fun u' => (kernelPairing_sub ψ _ _ ξ v _).symm) ?_
  refine (congrArg (Jacobi.Diagram.IsIntegralOverConfigurations o _) ?_).mpr
    ((hs.sub hc).isIntegralOverConfigurations_iff.2 (hsi.sub hci))
  rw [← Finset.sum_sub_distrib, ← F.sum_coordinate_mul_coordinate ξ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_sub_cancel_right]
  refine congrArg (F.coordinate i ξ * ·) ?_
  have hx₁ : x ∈ F.dom x₁ := by
    have h := (hχT (subset_tsupport χ (show χ z₀ ≠ 0 by simp [hV1 z₀ hxV]))).2
    rwa [mem_preimage, φc.left_inv hx] at h
  have hread : tupleReading g o F.flatFrames x₁ c (flatTuple p) i z₀ =
      pointCoeff (positiveFrameMap g o c x) (F.flatFrames.act x₁ x (flatTuple p x) i) := by
    simp only [tupleReading, DiracSystem.SectionCharts.reading]
    rw [φc.left_inv hx]
    rfl
  rw [hread, real_inner_comm, hvp, inner_vecProd_pointCoeff]
  have hk : F.flatFrames.act x₁ x (flatTuple p x) i k =
      (F.coordinate i).compContinuousAlternatingMap (sectionForm η (F.sec x₁) x) := by
    have h' : F.flatFrames.act x₁ x (flatTuple p x) i k =
        F.flatFrames.act x₁ x (F.toTuple η x) i k := by
      simp [FlatFrames.act_apply, hpη x]
    rw [h', F.act_toTuple (isAdjointForm_of_isTwistedCodiff g o hφ hη).1 hx₁]
    exact congrFun (formSingle_same k _) x
  rw [hk, hσx]
  have hfr : ∀ j, positiveFrameMap g o c x (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)
      (v j)) = v j := fun j =>
    (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).isInvertible.self_apply_inverse _
  exact (congrArg (fun w => F.coordinate i (η (F.sec x₁ x) w)) (funext hfr)).symm

end Gauge.AxelrodSinger

end
