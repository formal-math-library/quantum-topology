/-
A submanifold and its resolution have the same Floer cohomology.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Motion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearedFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedStrips
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Confined
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Degrees
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.ShiftGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.ShiftMotion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.StraightPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedProduct
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Origin

/-!
# The cohomology of a submanifold and of its resolution

A resolution of a submanifold lies over planes: over the origin it is the submanifold, and far out
it is the union of its resolved submanifolds.  A shift along the diagonals of the planes moves it
from the first place to the second.  So the Floer cohomology of the submanifold is that of a complex
whose generators are those of all resolved submanifolds.

## Main results

* `SymplecticKhovanov.IsResolution.exists_isGradedMotion`: the shift.
* `SymplecticKhovanov.IsResolution.joinedByMotion`: the motion.
* `SymplecticKhovanov.IsResolution.nonempty_signedCohomology_equiv`: the comparison.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T : Set E} {a g : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}
  {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The part of the manifold in a simply connected subset. -/
theorem simplyConnectedSpace_preimage (hι : IsKahlerEmbedding (d := d) ι) (hT : T ⊆ range ι)
    [SimplyConnectedSpace T] : SimplyConnectedSpace (ι ⁻¹' T) := by
  have e := hι.1.isEmbedding.homeomorphImage (ι ⁻¹' T)
  rw [image_preimage_eq_of_subset hT] at e
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [FiniteDimensional ℂ E]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [FiniteDimensional ℂ E] [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M] in
/-- The part of the product with the planes in the lines over a subset. -/
theorem preimage_withLines {s : ℝ} (hs : s ≠ 0) :
    planesEmbedding s N ι ⁻¹' withLines N T = (ι ⁻¹' T) ×ˢ antidiagonal N := by
  refine ext fun p => and_congr_right fun _ => forall_congr' fun k => ?_
  show (s • p.2 k).re + (s • p.2 k).im = 0 ↔ _
  rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, ← mul_add,
    mul_eq_zero_iff_left hs]

/-- **The shift of a resolution is a graded exact motion.** -/
theorem IsResolution.exists_isGradedMotion (h : IsResolution (range ι) η K a L b V θ r)
    (hs : 0 < 2 * r) (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) :
    IsExactSubset (d := d + N) (planesEmbedding (2 * r) N ι) ((ι ⁻¹' T) ×ˢ antidiagonal N) ∧
      IsExactMotion (d := d + N) (planesEmbedding (2 * r) N ι) shiftPlanes
        (fun r => shiftPlanes (-r)) (planesEmbedding (2 * r) N ι ⁻¹' V) ∧
      ∃ g', IsGradedMotion (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
          (planeVolume N η)) shiftPlanes ((ι ⁻¹' T) ×ˢ antidiagonal N)
            (planesEmbedding (2 * r) N ι ⁻¹' V) (fun p => g (ι p.1) - N / 4) g' ∧
        (∀ p, g' 0 p = θ (planesEmbedding (2 * r) N ι p)) ∧
        ∀ S m, g' 1 (m, vertex S) = θ (planesEmbedding (2 * r) N ι (m, corner 2 S)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hrange := range_planesEmbedding (N := N) (ι := ι) hs.ne'
  have hlines := preimage_withLines (N := N) (ι := ι) (T := T) hs.ne'
  have hη' := isVolumeFormOn_planeVolume (N := N) hη
  have hT' := isGradedLagrangian_withLines (N := N) hT
  have hV := h.isGradedLagrangian
  rw [← hrange] at hη' hT' hV
  have hcl : IsClosed (withLines N T) :=
    (hTc.isClosed.preimage (by fun_prop)).inter (isClosed_antidiagonal.preimage (by fun_prop))
  have hex₀ := isExactSubset_preimage hκ hT' hcl
  have hph := isPhasedPair_pullbackVolume hκ hη' hT'.2.2.2.2 hV.2.2.2.2
  rw [hlines] at hex₀ hph
  exact ⟨hex₀, isExactMotion_shiftPlanes hs hι (isExactSubset_preimage hκ hV h.isClosed),
    exists_isGradedMotion_shiftPlanes hκ hs (h.isResolved hι).mem_cross hph⟩

/-- **A motion joins the pair over the origin to the pair over the vertices.** -/
theorem IsResolution.joinedByMotion (h : IsResolution (range ι) η K a L b V θ r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    [SimplyConnectedSpace T] (hC : IsCompact C) (hJ : IsTamedStructure ι C J)
    (hs : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' K))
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
    {deg : M × (Fin N → ℂ) → ℤ} (hdeg : ∀ S m, deg (m, vertex S) = degL S m + N) :
    JoinedByMotion ((ι ⁻¹' T) ×ˢ antidiagonal N) (withPlanes N J)
      (planesEmbedding (2 * r) N ι ⁻¹' V) (fun p => degK p.1 + N) A
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hs0 : 0 < 2 * r := by linarith [h.pos]
  have hκ : IsKahlerEmbedding (d := d + N) (planesEmbedding (2 * r) N ι) :=
    isKahlerEmbedding_planesEmbedding hs0 hι
  have hrange : range (planesEmbedding (2 * r) N ι) = overPlanes (range ι) N :=
    range_planesEmbedding hs0.ne'
  obtain ⟨hex₀, hF, g', hg, hg0, hg1⟩ := h.exists_isGradedMotion hs0 hι hη hT hTc
  have hVr := h.isResolved hι
  have hV := h.isGradedLagrangian.1
  rw [← hrange] at hV
  have hshift : shiftPlanes 0 '' ((planesEmbedding (2 * r) N ι) ⁻¹' V) =
    (planesEmbedding (2 * r) N ι) ⁻¹' V := by
    have h1 : shiftPlanes (N := N) (M := M) 0 = id := funext fun p => by
      simp [shiftPlanes, diagonalShift]
    rw [h1, image_id]
  -- the structures
  have hJt : IsTamedStructure (planesEmbedding (2 * r) N ι) ({m | ‖ι m‖ ≤ R} ×ˢ univ)
    (withPlanes N J) := by
    have h := isTamedStructure_withPlanes (N := N) hs0 hι hJ
    exact ⟨h.1, h.2, fun t ht p hp => h.3 t ht p fun hC => hp ⟨hCR _ hC.1, trivial⟩⟩
  obtain ⟨𝒜, h𝒜, h𝒜0, h𝒜1, h𝒜s⟩ := exists_isTamedFamily_of_isSheared hJt hAt
    (isSheared_withPlanes hJ.1 _) hA
  have hTc' : IsCompact (ι ⁻¹' T) := (hι.1.isEmbedding.isInducing.isCompact_preimage_iff hT.1).2 hTc
  obtain ⟨W, W', hW⟩ := hVr.exists_isConfinedMotion hι hTc' hC hJ h𝒜s
  -- the ends
  have hs₀ := h.isStraightPair hs0 hι hs
  have hr₀ := h.isRegularFor hs0 hJ.1 hr
  have hs₁ := hVr.isStraightPair_shift hs'
  have hd₀ := h.hasDegrees hs0 hdK
  rw [← show g' 0 = θ ∘ (planesEmbedding (2 * r) N ι) from funext hg0] at hd₀
  have hd₁ := h.hasDegrees_vertex hι hdL (g' := g' 1) (fun S m _ => hg1 S m) hdeg
  -- framings
  have hf₀ : IsStablyFramed (d + N)
    ((planesEmbedding (2 * r) N ι) '' ((ι ⁻¹' T) ×ˢ antidiagonal N)) := by
    rw [← preimage_withLines hs0.ne', image_preimage_eq_of_subset (hrange ▸ fun p hp => hT.1 hp.1)]
    exact isStablyFramed_withLines hTf
  have hf₁ : IsStablyFramed (d + N)
    ((planesEmbedding (2 * r) N ι) '' ((planesEmbedding (2 * r) N ι) ⁻¹' V)) := by
    rw [image_preimage_eq_of_subset hV]
    exact h.isStablyFramed
  have hsc₃ : SimplyConnectedSpace (ι ⁻¹' T) := simplyConnectedSpace_preimage hι hT.1
  have hsc₀ : SimplyConnectedSpace ((ι ⁻¹' T) ×ˢ antidiagonal N : Set (M × (Fin N → ℂ))) := by
    have h1 : ContractibleSpace (antidiagonal N) := by
      refine Convex.contractibleSpace (s := antidiagonal N) ?_ ⟨0, fun k => by simp⟩
      intro x hx y hy a b _ _ _ k
      have h2 := hx k
      have h3 := hy k
      simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      linear_combination a * h2 + b * h3
    have : SimplyConnectedSpace (antidiagonal N) := SimplyConnectedSpace.ofContractible _
    have := _root_.SimplyConnectedSpace.prod (X := ι ⁻¹' T) (Y := antidiagonal N)
    exact (Homeomorph.Set.prod (ι ⁻¹' T) (antidiagonal N)).toHomotopyEquiv.simplyConnectedSpace
  have := h.simplyConnected
  have hsc₁ : SimplyConnectedSpace ((planesEmbedding (2 * r) N ι) ⁻¹' V) :=
    simplyConnectedSpace_preimage hκ hV
  exact ⟨hW, hF, hκ, h𝒜, h𝒜0, h𝒜1, hshift, rfl, hs₀, hs₁, hex₀, hg, hd₀, hd₁, hr₀, hAr, hf₀, hf₁,
    hsc₀, hsc₁⟩

/-- **The cohomology of a submanifold is that of its resolution, shifted outwards.** -/
theorem IsResolution.nonempty_signedCohomology_equiv [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (h : IsResolution (range ι) η K a L b V θ r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    [SimplyConnectedSpace T] (hK : IsGradedLagrangian (range ι) η K a) (hKc : IsClosed K)
    [SimplyConnectedSpace K] (hC : IsCompact C) (hJ : IsTamedStructure ι C J)
    (hs : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' K))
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
    (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) (ι ⁻¹' T) (ι ⁻¹' K))
    (o' : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
      ((ι ⁻¹' T) ×ˢ antidiagonal N) (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)))
    (𝕜 : Type) [Field 𝕜] (k : ℤ) :
    signedDifferential 𝕜 o' A ∘ₗ signedDifferential 𝕜 o' A = 0 ∧
      Nonempty (SignedCohomology 𝕜 o J degK k ≃ₗ[𝕜] SignedCohomology 𝕜 o' A deg (k + N)) := by
  have hs0 : 0 < 2 * r := by linarith [h.pos]
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hTc' : IsCompact (ι ⁻¹' T) := (hι.1.isEmbedding.isInducing.isCompact_preimage_iff hT.1).2 hTc
  have hsc₃ : SimplyConnectedSpace (ι ⁻¹' T) := simplyConnectedSpace_preimage hι hT.1
  have hsc₄ : SimplyConnectedSpace (ι ⁻¹' K) := simplyConnectedSpace_preimage hι hK.1
  -- the systems of orientations
  have hsame := (h.joinedByMotion hι hη hT hTc hTf hC hJ hs hr hs' hdK hdL hCR hA hAt hAr
    hdeg).sameSignedCohomology 𝕜
  obtain ⟨o₀⟩ := hsame.nonempty_fst
  obtain ⟨e₃⟩ := hsame.nonempty_equiv o₀ o' (k + N)
  rw [add_zero] at e₃
  obtain ⟨o₁, ho₁⟩ := h.exists_signedCohomology_equiv hs0 hJ.1 hr (fun x hx y hy =>
    hJ.finite_rigidStrips_of_isCompact hι hs (isExactSubset_preimage hι hT hTc.isClosed)
      (isExactSubset_preimage hι hK hKc) (isPhasedPair_pullbackVolume hι hη hT.2.2.2.2 hK.2.2.2.2)
      hdK hr hx hy hC hTc'
      ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff hK.1).2 h.isCompact)) o₀
  obtain ⟨e₂⟩ := (ho₁ 𝕜).2 (fun p => degK p.1 + N) (k + N)
  -- the systems of the pair over the origin
  have hJ' : IsTamedPath (d := d) (ι ⁻¹' T) (ι ⁻¹' K) J := hJ.isTamedPath hι
    ((isExactSubset_preimage hι hT hTc.isClosed).inducedForm_eq_zero hι hs.flattened_fst)
    ((isExactSubset_preimage hι hK hKc).inducedForm_eq_zero hι hs.flattened_snd)
  obtain ⟨f, hf⟩ := hs.exists_differsAtGenerators hTc'.isClosed
    (hKc.preimage hι.1.contMDiff.continuous) hJ'
    (isPhasedPair_pullbackVolume hι hη hT.2.2.2.2 hK.2.2.2.2) o o₁
  obtain ⟨⟨e₁⟩, -⟩ := SeidelSmith.nonempty_signedCohomology_equiv hf 𝕜 degK k
  obtain ⟨e₄⟩ := nonempty_gradedCohomology_shift (D := signedDifferential 𝕜 o₁ J)
    (C := fun i => Finsupp.supported 𝕜 𝕜 {x | degK x.1 + N = i})
    (C' := fun i => Finsupp.supported 𝕜 𝕜 {x | degK x.1 = i}) (c := N)
    (fun i => by simp only [add_left_inj]) k
  exact ⟨hsame.comp_self_snd o', ⟨e₁.trans (e₄.symm.trans (e₂.symm.trans e₃))⟩⟩

end SymplecticKhovanov
