/-
The propagator kernel of an acyclic flat connection.
-/
import Canon.Bridge.Proofs.Manifold.Parallelisable
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.Manifold.StandardFraming.Smoothing

/-!
# The propagator kernel

A closed connected oriented three-manifold has an orthonormal framing for every metric.  So every
acyclic flat connection over it has a propagator kernel, which is unique at pairs of points over
distinct points.

## Main results

* `Gauge.AxelrodSinger.exists_isPropagatorKernel`.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

/-- **The propagator kernel.**  An acyclic flat connection over a closed connected oriented
three-manifold has a propagator kernel for every metric and every invariant inner product, and only
one at pairs of points over distinct points. -/
theorem exists_isPropagatorKernel {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [CompactSpace G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
    [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
    (hΘ : IsAcyclic Θ)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) :
    ∃ L, IsPropagatorKernel Θ g o B L ∧ ∀ L', IsPropagatorKernel Θ g o B L' →
      ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := N.exists_coframe
  obtain ⟨σ, hσ, hpos⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  let b : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = σ x (EuclideanSpace.single i 1) := fun i x => by simp [b]
  have hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => σ x (EuclideanSpace.single i 1)) univ := by
    simp only [← hb]
    exact ⟨fun {x} _ => (b x).linearIndependent, fun {x} _ => (b x).span_eq.ge, fun i => by
      simp only [hb]
      exact (hσ _).contMDiffOn⟩
  obtain ⟨τ, hτ, -⟩ := exists_isOrthonormalFraming o hf hpos g
  obtain ⟨L, -, hL, -⟩ := exists_isPropagatorKernel_isPolarKernel hB hΘ hτ
  exact ⟨L, hL, fun L' hL' p q hpq => eq_of_isPropagatorKernel
    (fun _ ψ hψ => (existsUnique_isTwistedLaplacian hB hΘ hψ).exists) hL hL' hpq⟩

end Gauge.AxelrodSinger
