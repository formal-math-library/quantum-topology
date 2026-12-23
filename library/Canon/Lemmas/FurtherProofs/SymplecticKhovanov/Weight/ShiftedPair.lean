/-
The pair of the lines and a shifted resolution.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Comparison

/-!
# The lines and a shifted resolution

A resolution that is shifted outwards meets the lines in the planes over the vertices.  All that the
discs between the two need is put together here: they are transverse, exact and graded, lie over a
compact part of the manifold, and their suspension has a framing.

## Main definitions

* `SymplecticKhovanov.IsShiftedPair hs hι η L₀ V deg`: the lines over `L₀` and the submanifold `V`.

## Main results

* `SymplecticKhovanov.IsResolution.isShiftedPair`: the shifted resolutions.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith
open SeidelSmith.StripIndex (IsPhasedPair)
open FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {s : ℝ}

/-- The lines over the compact subset `L₀` and the closed submanifold `V` of the product with the
planes, which lies over a compact subset and over the shifted axes, are transverse.  They are exact,
have phases for the volume form `η` which give the common points the degrees `deg`, and their
suspension has a framing. -/
structure IsShiftedPair (hs : 0 < s) (hι : IsKahlerEmbedding (d := d) ι)
    (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L₀ : Set M) (V : Set (M × (Fin N → ℂ)))
    (deg : M × (Fin N → ℂ) → ℤ) : Prop where
  isStraightPair : IsStraightPair (d := d + N) (L₀ ×ˢ antidiagonal N) V
  isCompact : IsCompact L₀
  isClosed : IsClosed V
  exists_isCompact : ∃ C : Set M, IsCompact C ∧ ∀ p ∈ V, p.1 ∈ C
  mem_cross : ∀ p ∈ V, ∀ k, p.2 k ∈ diagonalShift 1 '' cross
  finite_inter : ((L₀ ×ˢ antidiagonal N) ∩ V).Finite
  isExactSubset_fst : IsExactSubset (d := d + N) (planesEmbedding s N ι) (L₀ ×ˢ antidiagonal N)
  isExactSubset_snd : IsExactSubset (d := d + N) (planesEmbedding s N ι) V
  exists_hasDegrees : ∃ gα gβ, IsPhasedPair
    (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι) (planeVolume N η))
      (L₀ ×ˢ antidiagonal N) V gα gβ ∧ HasDegrees (d := d + N) (L₀ ×ˢ antidiagonal N) V gα gβ deg
  exists_framedTori : ∃ f : FramedTori (d := d + N + (1 + 1)) (restingSet (L₀ ×ˢ antidiagonal N))
    (movingSet (fun _ => id) V), f.ExtendsLocally

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T : Set E} {a g : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}

/-- **The lines and the shifted resolution** are such a pair. -/
theorem IsResolution.isShiftedPair [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [FiniteDimensional ℂ E]
    (h : IsResolution (range ι) η K a L b V θ r) (hs : 0 < 2 * r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    (hs' : ∀ S, IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' L S)) {degL : (Fin N → Bool) → M → ℤ}
    (hdL : ∀ S, HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' L S) (g ∘ ι) (b S ∘ ι) (degL S))
    {deg : M × (Fin N → ℂ) → ℤ} (hdeg : ∀ S m, deg (m, vertex S) = degL S m + N) :
    IsShiftedPair hs hι η (ι ⁻¹' T) (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) deg := by
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hrange := range_planesEmbedding (N := N) (ι := ι) hs.ne'
  obtain ⟨hex₀, hF, g', hg, hg0, hg1⟩ := h.exists_isGradedMotion hs hι hη hT hTc
  have hV := h.isResolved hι
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs₁ := hV.isStraightPair_shift hs'
  have hd₁ := h.hasDegrees_vertex hι hdL (g' := g' 1) (fun S m _ => hg1 S m) hdeg
  have hTc' : IsCompact (ι ⁻¹' T) :=
    (hι.1.isEmbedding.isInducing.isCompact_preimage_iff hT.1).2 hTc
  have hfin := hV.finite_inter hs' hTc'
  obtain ⟨C, hC, hVC⟩ := hV.exists_isCompact
  refine ⟨hs₁, hTc', isClosed_shiftPlanes hV.isClosed 1, ⟨C, hC, ?_⟩, ?_, hfin, hex₀,
    hF.isExactSubset hκ h11, ⟨_, _, hg.isPhasedPair 1 h11, hd₁⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hVC p hp
  · rintro _ ⟨p, hp, rfl⟩ k
    exact mem_image_of_mem _ (hV.mem_cross p hp k)
  · -- the constant motion
    obtain ⟨k, hk, hkV⟩ := hF.exact
    have hF' : IsExactMotion (d := d + N) (planesEmbedding (2 * r) N ι) (fun _ => shiftPlanes 1)
        (fun _ => shiftPlanes (-1)) (planesEmbedding (2 * r) N ι ⁻¹' V) :=
      ⟨hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd),
        hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_snd), fun _ => hF.leftInverse 1,
        fun _ => hF.rightInverse 1, fun _ => k 1, hk.comp (contMDiff_const.prodMk contMDiff_snd),
        fun _ _ => hkV 1 h11⟩
    have hg' : IsGradedMotion (pullbackVolume hκ (planeVolume N η)) (fun _ => shiftPlanes 1)
        ((ι ⁻¹' T) ×ˢ antidiagonal N) (planesEmbedding (2 * r) N ι ⁻¹' V)
          (fun p => g (ι p.1) - N / 4) fun _ => g' 1 :=
      ⟨fun _ _ => hg.isPhasedPair 1 h11, hg.continuousOn.comp (f := fun q : ℝ × _ => ((1 : ℝ), q.2))
        (by fun_prop) fun q hq => ⟨h11, hq.2⟩⟩
    obtain ⟨ν', gα, gβ, -, hdeg'⟩ := hg'.exists_isPhasedPair hF'
    have hd := hasDegrees_suspension (F := fun _ => shiftPlanes 1) (g := fun _ => g' 1)
      (deg := fun _ => deg) hdeg' hd₁ hd₁
    have hmov : movingSet (fun _ => shiftPlanes 1) (planesEmbedding (2 * r) N ι ⁻¹' V) =
        movingSet (fun _ => id) (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) := by
      simp only [movingSet, image_id]
    rw [← hmov]
    refine exists_framedTori_suspension hκ hF' hs₁ hex₀ hd ?_ ?_ ?_
    · rw [restingSet_inter_movingSet]
      refine (hfin.prod (finite_range corners)).subset ?_
      rintro p ⟨b, hb, hp⟩
      exact ⟨hp, b, hb.symm⟩
    · rw [← preimage_withLines hs.ne', image_preimage_eq_of_subset (hrange ▸ fun p hp => hT.1 hp.1)]
      exact isStablyFramed_withLines hTf
    · rw [image_preimage_eq_of_subset (hrange ▸ h.isGradedLagrangian.1)]
      exact h.isStablyFramed

end SymplecticKhovanov
