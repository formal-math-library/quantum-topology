/-
The pairing of the cut-off parametrix with a form along a parallel section.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Tuple
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartPairForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CutIntegral
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.IntegralReduction
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ParametrixPolar
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SectionPairing
import Canon.Manifold.Orientation.Prod

/-!
# The pairing of the cut-off parametrix

A kernel whose values in a parallel section near the second point are those of the parametrix in
a chart, cut off there, times the inner product pairs with a form to the inner products of the
cut-off parametrix with the readings of the components of the form in that chart and section.

## Main results

* `Gauge.AxelrodSinger.chartPairForm_parametrixForm_apply`: the values of the parametrix.
* `Gauge.AxelrodSinger.isVolumeCoefficient_singular`: the pairing.
-/

open MulOpposite Module Set Filter Manifold FormCoeff Gauge.AxelrodSinger.Parametrix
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
  {o : Manifold.Orientation (𝓡 3) M} {c : M}
  {K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
    FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}

/-- The inverse of the frame of a chart at a point of it. -/
theorem inverse_positiveFrameMap_apply {x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) a =
      (positiveFrameInChart g o c (extChartAt (𝓡 3) c x)).inverse
        (tangentCoordChange (𝓡 3) x c x a) := by
  refine (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).isInvertible.inverse_apply_eq.2 ?_
  rw [positiveFrameMap_eq hx]
  refine Eq.trans ?_ (congrArg (tangentCoordChange (𝓡 3) c x x)
    ((isInvertible_positiveFrameInChart (g := g) (o := o)
      ((extChartAt (𝓡 3) c).map_source hx)).self_apply_inverse
        (tangentCoordChange (𝓡 3) x c x a)).symm)
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source x))).symm

/-- The values of the parametrix at two points of the chart, in their frames. -/
theorem chartPairForm_parametrixForm_apply {x y : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (hy : y ∈ (extChartAt (𝓡 3) c).source)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    chartPairForm c (parametrixForm g o c K) (x, y) u =
      pairForm ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ •
          K (extChartAt (𝓡 3) c x) (extChartAt (𝓡 3) c y - extChartAt (𝓡 3) c x))
        fun j => (((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (u j).1,
          ((positiveFrameMap g o c y).inverse : E₃ →L[ℝ] E₃) (u j).2) := by
  have hxy : (x, y) ∈ (chartAt (ModelProd E₃ E₃) (c, c)).source := by
    rw [← extChartAt_source (I := (𝓡 3).prod (𝓡 3)), extChartAt_prod]
    exact ⟨hx, hy⟩
  refine (Manifold.pullback_apply _ _ (x, y) u).trans ?_
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxy,
    tangentCoordChange_prod (I := 𝓡 3) (J := 𝓡 3) (p := (x, y)) (q := (c, c))
      ⟨mem_extChartAt_source (I := 𝓡 3) x, hx⟩ ⟨mem_extChartAt_source (I := 𝓡 3) y, hy⟩]
  rw [extChartAt_prod]
  refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans
    (congrArg (pairForm _) (funext fun j => Prod.ext ?_ ?_))
  · exact (inverse_positiveFrameMap_apply hx (u j).1).symm
  · exact (inverse_positiveFrameMap_apply hy (u j).2).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {k : ℕ}

/-- **The pairing of the cut-off parametrix with a form**, at the points of the sections of the
frames: the inner products with the readings of the form in the chart and the section at `x₁`. -/
theorem isVolumeCoefficient_singular (F : AdjointFrames Θ B) {x x₁ : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (hχT : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' F.dom x₁)
    {p : P.E} {ξ : E}
    (hLb : ∀ (b : G) (q : P.E) (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L p (op b • q) u ξ ζ = L p q u ξ (LieGroup.adjoint I G b ζ))
    (hL : ∀ y ∈ (extChartAt (𝓡 3) c).source, y ∈ F.dom x₁ →
      ∀ i (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        L p (F.sec x₁ y) u ξ (F.basis i) = χ (extChartAt (𝓡 3) c y) *
          (F.coordinate i ξ * chartPairForm c (parametrixForm g o c K) (x, y) u))
    (hL0 : ∀ q, P.proj q ∉ (extChartAt (𝓡 3) c).symm '' tsupport χ → L p q = 0)
    {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hψ : IsEquivariantFamily I ψ) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    IsVolumeCoefficient g o
      (fun y u => kernelPairing L ψ p (F.sec (y 0) (y 0)) ξ v fun i => u (0, i))
      ((extChartAt (𝓡 3) c).source.indicator fun y => ∑ i, F.coordinate i ξ *
        ((hodgeDensity g o c (extChartAt (𝓡 3) c x))⁻¹ *
          ⟪tupleReading g o F.flatFrames x₁ c (F.toTuple ψ) i (extChartAt (𝓡 3) c y),
            cutKernel χ K (extChartAt (𝓡 3) c x) (extChartAt (𝓡 3) c y)
              (vecProd fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j))⟫)) := by
  set φ := extChartAt (𝓡 3) c
  have hzero : ∀ d y, y ∉ φ.symm '' tsupport χ →
      kernelPairing L ψ p (F.sec y y) ξ v
        (fun i => positiveFrameMap g o d y (EuclideanSpace.single i 1)) = 0 := fun d y hy => by
    simp [kernelPairing,
      hL0 (F.sec y y) (by rwa [((F.isParallel y).2.2 y (F.mem y)).1])]
  refine isVolumeCoefficient_kernelPairing (q := fun y => F.sec y y) fun d y hd => ?_
  by_cases hys : y ∈ φ.source
  swap
  · rw [indicator_of_notMem hys, hzero d y]
    exact fun ⟨z, hz, he⟩ => hys (he ▸ φ.map_target (hχT hz).1)
  rw [indicator_of_mem hys, kernelPairing_positiveFrameMap_change hd hys]
  by_cases hy1 : y ∈ F.dom x₁
  swap
  · have hy : y ∉ φ.symm '' tsupport χ := fun ⟨z, hz, he⟩ => hy1 (he ▸ (hχT hz).2)
    have hχ0 : χ (φ y) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      hy ⟨φ y, h', φ.left_inv hys⟩
    simp [hzero c y hy, cutKernel, hχ0]
  obtain ⟨b, hb⟩ := P.exists_smul_eq (((F.isParallel x₁).2.2 y hy1).1.trans
    ((F.isParallel y).2.2 y (F.mem y)).1.symm)
  have hmove : kernelPairing L ψ p (F.sec y y) ξ v
      (fun i => positiveFrameMap g o c y (EuclideanSpace.single i 1)) =
      kernelPairing L ψ p (F.sec x₁ y) ξ v
        (fun i => positiveFrameMap g o c y (EuclideanSpace.single i 1)) := by
    have h1 : ∀ z : E, LieGroup.adjoint I G (1 : G) z = z := fun z => adjointMap_one_apply I z
    have hp1 : op (1 : G) • p = p := by rw [op_one, one_smul]
    have h := kernelPairing_smul_smul (L := L) (I := I) (fun a q w => hψ a q w) 1 b p
      (F.sec x₁ y) (fun u ξ ζ => by rw [hp1, h1]; exact hLb b _ u ξ ζ) ξ v
      (fun i => positiveFrameMap g o c y (EuclideanSpace.single i 1))
    rwa [hp1, h1, hb] at h
  rw [hmove, kernelPairing_positiveFrameMap F hys (F.sec x₁) p ξ v
    ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃)
    (fun i => (χ (φ y) * F.coordinate i ξ) •
      ((hodgeDensity g o c (φ x))⁻¹ • K (φ x) (φ y - φ x))) fun i u => by
      rw [hL y hys hy1 i u, chartPairForm_parametrixForm_apply hx hys, map_smul pairForm
        (χ (φ y) * F.coordinate i ξ), ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_assoc]
      rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hW : tupleReading g o F.flatFrames x₁ c (F.toTuple ψ) i (φ y) =
      pointCoeff (positiveFrameMap g o c y) (formSingle (k + 1)
        (fun y => (F.coordinate i).compContinuousAlternatingMap (sectionForm ψ (F.sec x₁) y)) y) := by
    simp only [tupleReading, DiracSystem.SectionCharts.reading]
    rw [φ.left_inv hys]
    exact congrArg (pointCoeff (positiveFrameMap g o c y)) (F.act_toTuple hψ hy1 i)
  rw [← hW]
  simp only [cutKernel, _root_.smul_apply, real_inner_smul_right, real_inner_comm (tupleReading g o F.flatFrames x₁ c (F.toTuple ψ) i _)]
  ring_nf
  rfl

end Gauge.AxelrodSinger

end
