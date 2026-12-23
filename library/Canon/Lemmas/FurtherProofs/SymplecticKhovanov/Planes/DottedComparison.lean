/-
A submanifold and its resolution have the same Floer cohomology with dots.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Motion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Comparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.OriginDots

/-!
# The cohomology with dots of a submanifold and of its resolution

The motion that joins a submanifold to its resolution, shifted outwards, does not move the points of
the first factor.  So the cohomologies with the dots of conditions on these points are the same.

## Main results

* `SymplecticKhovanov.IsResolution.hasDots`: the cohomology with dots of the resolution.
-/

open Set HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis MeasureTheory
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {d N m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : M → E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T : Set E} {a g : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}
  {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **The cohomology with dots of a submanifold is that of its resolution, shifted outwards.** -/
theorem IsResolution.hasDots (h : IsResolution (range ι) η K a L b V θ r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    [SimplyConnectedSpace T] (hK : IsGradedLagrangian (range ι) η K a) (hC : IsCompact C)
    (hJ : IsTamedStructure ι C J) (hs : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' K))
    (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K))
    (hs' : ∀ S, IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' L S)) {degK : M → ℤ}
    (hdK : HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' K) (g ∘ ι) (a ∘ ι) degK)
    {degL : (Fin N → Bool) → M → ℤ}
    (hdL : ∀ S, HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' L S) (g ∘ ι) (b S ∘ ι) (degL S)) {R : ℝ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    (hCR : ∀ m ∈ C, ‖ι m‖ ≤ R) (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (hAt : IsTamedStructure (planesEmbedding (2 * r) N ι) ({m | ‖ι m‖ ≤ R} ×ˢ univ) A)
    (hAr : IsRegularFor A ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)))
    {deg : M × (Fin N → ℂ) → ℤ} (hdeg : ∀ S m, deg (m, vertex S) = degL S m + N)
    {P : Fin m → PointCondition d M} (hP : ∀ i c, IsClosed ((P i).fibre c)) {F : Type} [Field F]
    {U : DottedSpace F} (hU : HasDots F J (ι ⁻¹' T) (ι ⁻¹' K) degK P U) :
    HasDots F A ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) deg (fun i => (P i).overPlanes N)
      (U.shift N) := by
  have hm := h.joinedByMotion hι hη hT hTc hTf hC hJ hs hr hs' hdK hdL hCR hA hAt hAr hdeg
  have hfst : ContMDiff 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞
      (Prod.fst : (M × (Fin N → ℂ)) × PlanePair → M × (Fin N → ℂ)) :=
    contMDiff_fst.comp contMDiff_ofJoined
  have hI := isAlmostComplexPath_complexStructurePath hι
  have hc {Q : Set E} (hQ : Q ⊆ range ι) (hQc : IsCompact Q) : IsCompact (ι ⁻¹' Q) :=
    (hι.1.isEmbedding.isInducing.isCompact_preimage_iff hQ).2 hQc
  obtain ⟨_, _, _, _, _, _, _, _, _, hconf⟩ := hJ.exists_isConfinedPair_of_isCompact hι hs
    (isExactSubset_preimage hι hT hTc.isClosed) (isExactSubset_preimage hι hK h.isCompact.isClosed)
    hC (hc hT.1 hTc) (hc hK.1 h.isCompact)
  have hind := hs.hasIndices hconf.tamedPath hI
    (isPhasedPair_pullbackVolume hι hη hT.2.2.2.2 hK.2.2.2.2) hdK hr
  exact hm.hasDots (H := fun i => ((P i).overPlanes N).comap hfst)
    (fun i c => (hP i c).preimage (continuous_fst.comp continuous_fst))
    (h.toIsTrace.hasDots (by linarith [h.pos]) hJ.1 hr
      (fun _ hx _ hy => hconf.finite_rigidStrips_of_hasIndices hind hI hx hy)
      (fun i => hconf.ae_finite_rigidMembers hind (P i) (hP i)) hU (hm.signedInjection F).1)

end SymplecticKhovanov
