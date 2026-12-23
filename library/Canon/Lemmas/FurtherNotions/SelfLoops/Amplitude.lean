/-
The contribution of perturbative Chern-Simons theory for one propagator, and the amplitude of the
connected graphs.
-/
import Canon.Lemmas.FurtherNotions.SelfLoops.Contraction
import Canon.Lemmas.FurtherNotions.SelfLoops.EdgeForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.ConnectedAmplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.SmoothPart
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalInvariance

/-!
# The contribution for one propagator

Around an acyclic flat connection all propagators with their smooth part on the diagonal give the
same sum over the connected graphs.  Only the part of the value at pairs of equal points that is
antisymmetric in the indices plays a part: it may be any value whose antisymmetric part is the
self-loop contraction.  Up to the sign `(-1)^l` the sum is the amplitude of the connected graphs
with `l + 1` loops.

## Main results

* `FurtherNotions.SelfLoops.isLoopContribution_iff_isKernelLoopSum`: the sum for one propagator.
* `FurtherNotions.SelfLoops.isLoopContribution_iff_of_isSelfLoopContraction`: the self-loop contraction.
* `FurtherNotions.SelfLoops.isConnectedAmplitude_iff_isLoopContribution`: the amplitude.
-/

open Module Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger StatementNotions
  StatementNotions.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SelfLoops

/-- **Any one propagator with its smooth part on the diagonal gives the contribution.** -/
theorem isLoopContribution_iff_isKernelLoopSum {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
    [IsManifold I' ∞ P.E]
    {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hΘ : IsAcyclic Θ) (hL : IsPropagatorKernel Θ g o B L) (hd : Gauge.HasDiagonalValue Θ L)
    {l : ℕ} {r : ℝ} : IsLoopContribution Θ g o B l r ↔ IsKernelLoopSum I o B L l r := by
  refine ⟨fun h => h.2.2.2 L hL hd, fun ⟨Z, hZ, hr⟩ => ⟨⟨⟨hL.1.1.eq⟩, hL.1.2⟩, hΘ, ⟨L, hL, hd⟩,
    fun L' hL' hd' => ⟨Z, fun D hD => ?_, hr⟩⟩⟩
  have hne : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q := fun p q h =>
    eq_of_isPropagatorKernel (fun _ _ hψ =>
      (existsUnique_isTwistedLaplacian ⟨⟨hL.1.1.eq⟩, hL.1.2⟩ hΘ hψ).exists) hL hL' h
  exact isGraphIntegral_congr hne (fun p v w ξ ζ => by rw [hd'.congr hd hne]) (hZ D hD)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E} {X : FramedFlatBundle 𝓘(ℝ, E) G}
  [ConnectedSpace X.manifold.carrier]
  {Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)}
  {L : X.bundle.E → X.bundle.E →
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {J : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)} {l : ℕ} {r : ℝ}

/-- **The contribution for a propagator whose value at pairs of equal points has the self-loop
contraction as its part antisymmetric in the indices.** -/
theorem isLoopContribution_iff_of_isSelfLoopContraction (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g X.manifold.orientation B L) (hJ : IsSelfLoopContraction Θ B L J)
    (hd : ∀ p v w ξ ζ, L p p ![(v, v), (w, w)] ξ ζ - L p p ![(v, v), (w, w)] ζ ξ =
      J p ![v, w] ![ξ, ζ]) :
    IsLoopContribution Θ g X.manifold.orientation B l r ↔
      IsKernelLoopSum 𝓘(ℝ, E) X.manifold.orientation B L l r := by
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  have hB := hL.1.1.eq
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ :=
    exists_isPolarKernel_eq ⟨⟨hL.1.1.eq⟩, hL.1.2⟩ X hΘ hL
  obtain ⟨L₁, hL₁, hd₁, hL₁₀⟩ := exists_hasDiagonalValue hp hB
    (isPropagatorKernel_congr hL hp.equivariant fun p q h => (heq p q h).symm)
  have hne : ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L₁ p q = L p q := fun p q h =>
    (hL₁₀ p q h).trans (heq p q h).symm
  have hc : ∀ p v w ξ ζ, L₁ p p ![(v, v), (w, w)] ξ ζ - L₁ p p ![(v, v), (w, w)] ζ ξ =
      L p p ![(v, v), (w, w)] ξ ζ - L p p ![(v, v), (w, w)] ζ ξ := fun p v w ξ ζ => by
    obtain ⟨ρ, hρ, h⟩ := hJ
    rw [hd, h, hd₁.antisymm p v w ξ ζ, eq_of_hasDiagonalValue hp hB hd₁ hL₁₀,
      ← antisymm_of_hasSmoothPartOnDiagonal hp hB heq hρ]
    ring
  rw [isLoopContribution_iff_isKernelLoopSum hΘ hL₁ hd₁]
  exact ⟨fun ⟨Z, hZ, hr⟩ => ⟨Z, fun D hD => isGraphIntegral_of_sub_swap hB hL.1.2.2
      (fun p q h => (hne p q h).symm) (fun p v w ξ ζ => (hc p v w ξ ζ).symm) (hZ D hD), hr⟩,
    fun ⟨Z, hZ, hr⟩ => ⟨Z, fun D hD => isGraphIntegral_of_sub_swap hB hL.1.2.2 hne hc (hZ D hD),
      hr⟩⟩

/-- **The amplitude of the connected graphs** with `l + 1` loops is the contribution of order `l`. -/
theorem isConnectedAmplitude_iff_isLoopContribution (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B) :
    IsConnectedAmplitude Θ g X.manifold.orientation B (l + 1) r ↔
      IsLoopContribution Θ g X.manifold.orientation B l r := by
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  obtain ⟨L, hL, -⟩ := (exists_isGraphIntegral X hB hΘ g).1
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ := exists_isPolarKernel_eq hB X hΘ hL
  exact isConnectedAmplitude_succ_iff hΘ hL hp heq r

end FurtherNotions.SelfLoops

end
