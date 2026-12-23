/-
A propagator kernel that is a polar kernel, from kernels over small sets of first points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValue
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Closed
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Exchange
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Gluing

/-!
# Existence of the polar propagator kernel

For an acyclic connection the Laplacian is invertible on smooth forms, so kernels over small sets
of first points with polar extensions glue to a propagator kernel.  Such a kernel is closed and
changes sign when its points are exchanged, so its boundary value makes it a polar kernel.

## Main results

* `Gauge.AxelrodSinger.exists_isPropagatorKernel_isPolarKernel_of_local`.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}

/-- **The propagator kernel is a polar kernel**, given kernels over small sets of first points
with polar extensions in every chart and parallel section. -/
theorem exists_isPropagatorKernel_isPolarKernel_of_local
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ)
    (hloc : ∀ (c : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s →
      ∀ x₁ ∈ U, x₁ ∈ (extChartAt (𝓡 3) c).source →
        ∃ (V : Set M) (L : P.E → P.E →
            (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
              (E →L[ℝ] E →L[ℝ] ℝ)),
          IsOpen V ∧ x₁ ∈ V ∧ V ⊆ U ∧ IsKernelOn Θ g o B V L ∧
            HasPolarExtensionOn B hτ c U V s L) :
    ∃ L ρ, IsPropagatorKernel Θ g o B L ∧ IsPolarKernel Θ B τ hτ L ρ := by
  have hsolve : ∀ {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ ψ → ∃ φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ :=
    fun _ hψ => (existsUnique_isTwistedLaplacian hB hΘ hψ).exists
  obtain ⟨L, hL, hface⟩ :=
    exists_isPropagatorKernel_of_isKernelOn hB (fun _ ψ hψ => hsolve ψ hψ) hloc
  obtain ⟨ρ, hρ⟩ := exists_isPolarKernel_of_face hB.1 hB.2.2 hL.2.1 hL.2.2.1
    (fun _ _ _ _ hs ht _ hx hc hne => extDeriv_kernelSectionForm_eq_zero hL hsolve hs ht hx hc hne)
    (fun _ _ hpq v ξ ζ => kernel_swap_eq_neg hL hsolve hpq v ξ ζ) hface
  exact ⟨L, ρ, hL, hρ⟩

end Gauge.AxelrodSinger

end
