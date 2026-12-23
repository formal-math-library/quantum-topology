/-
The integral of the kernel of the correction against a form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CorrectionKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SectionPairing

/-!
# The integral of the kernel of the correction

At a point `x` the kernel of the correction pairs with a form, on positive orthonormal frames of
the second point, as the inner product of a combination of its sections with the tuple of the
form.  So the integral over the second point is the inner product of the two by the volume.

## Main definitions

* `Gauge.AxelrodSinger.correctionSection`: the combination of the sections.

## Main results

* `Gauge.AxelrodSinger.isVolumeCoefficient_kernelPairing_correctionKernel`.

This file contains lemmas and auxiliary definitions only.
-/

open Module Manifold FormCoeff DiracSystem.SectionCharts
open Jacobi.Diagram (IsIntegralOverConfigurations)
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  (F : AdjointFrames Θ B) (c : M)
  (u : EuclideanSpace ℝ (Fin 3) → Fin (finrank ℝ E) → Finset (Fin 3) →
    (flatCharts g o F.flatFrames).sections)

/-- The combination of the sections of the coordinates of `x` that pairs for a vector of the Lie
algebra and tangent vectors at `x`. -/
def correctionSection (x : M) (ξ : E) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    (flatCharts g o F.flatFrames).sections :=
  ∑ a, ∑ S, (B ξ (F.basis a) *
    vecProd (fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) S) •
      u (extChartAt (𝓡 3) c x) a S

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The tuple of the combination at a point. -/
theorem flatTuple_correctionSection (x y : M) (ξ : E) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (i : Fin (finrank ℝ E)) :
    flatTuple (correctionSection F c u x ξ v) y i =
      ∑ a, ∑ S, (B ξ (F.basis a) *
        vecProd (fun j => ((positiveFrameMap g o c x).inverse : E₃ →L[ℝ] E₃) (v j)) S) •
          flatTuple (u (extChartAt (𝓡 3) c x) a S) y i := by
  simp only [flatTuple, correctionSection, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply]
  rfl

variable {F c u} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {σ σ' : M → P.E}

omit [T2Space M] in
/-- **The coefficient of the pairing** is the inner product of the combination with the tuple of
the form. -/
theorem isVolumeCoefficient_kernelPairing_correctionKernel (hτo : IsOrthonormalFraming g o τ)
    (hσ : ∀ x, P.proj (σ x) = x) (hσ' : ∀ y, σ' y = F.sec y y) {k : ℕ}
    {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {w : (flatCharts g o F.flatFrames).sections} (hw : flatTuple w = F.toTuple ψ)
    (x : M) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    IsVolumeCoefficient g o
      (fun y u' => kernelPairing (correctionKernel F τ c u σ σ') ψ (σ x) (σ' (y 0)) ξ v
        fun i => u' (0, i))
      (flatInner g o (flatTuple (correctionSection F c u x ξ v)) (flatTuple w)) := by
  refine isVolumeCoefficient_kernelPairing fun d y hy => ?_
  refine (kernelPairing_eq_of_isPosOrthoFrame (isPosOrthoFrame_positiveFrameMap hy)
    (hτo.isPosOrthoFrame y) (σ x) (σ' y) ξ v).trans ?_
  refine (kernelPairing_correctionKernel F τ c u hσ hσ' x y ψ ξ v).trans ?_
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_
    ((isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source y)).inner_pointCoeff
      (hτo.isPosOrthoFrame y) _ _)
  refine congrArg₂ (fun a b => ⟪a, b⟫) ?_ ?_
  · simp only [flatTuple_correctionSection, map_sum, map_smul]
  · rw [hw, hσ']
    rfl

variable [CompactSpace M]

end Gauge.AxelrodSinger

end
