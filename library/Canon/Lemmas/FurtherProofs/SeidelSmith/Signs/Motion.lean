/-
Pairs of subsets that a motion joins.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedStrips

/-!
# Pairs of subsets that a motion joins

If a confined motion joins two pairs of subsets, which are graded, simply connected and stably
framed, then their Floer cohomologies with signs are the same.

## Main definitions

* `SeidelSmith.JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁`: a motion joins `L₀`, `T₀` to `L₀`, `T₁`.

## Main results

* `SeidelSmith.JoinedByMotion.symm`: the motion backwards.
* `SeidelSmith.JoinedByMotion.exists_isConfinedPair`: the discs at the start are confined.
* `SeidelSmith.JoinedByMotion.sameSignedCohomology`: the cohomologies are the same.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {L₀ : Set M} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {T₀ T₁ : Set M} {deg₀ deg₁ : M → ℤ}

/-- The subsets `L₀`, `T₀` with the structure `J₀` and the degrees `deg₀` of their common points are
the start of a graded exact motion of the second subset, and `L₀`, `T₁` with `J₁` and `deg₁` are its
end.  The motion confines the discs. -/
inductive JoinedByMotion (L₀ : Set M) (J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (T₀ : Set M)
    (deg₀ : M → ℤ) (J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (T₁ : Set M) (deg₁ : M → ℤ) : Prop
  | intro {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : M → E} {F F' : ℝ → M → M} {L₁ K W W' : Set M}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ}
    {g : ℝ → M → ℝ} (hW : IsConfinedMotion J F L₀ L₁ W W') (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι K J) (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁)
    (hT₀ : F 0 '' L₁ = T₀) (hT₁ : F 1 '' L₁ = T₁) (hs₀ : IsStraightPair (d := d) L₀ T₀)
    (hs₁ : IsStraightPair (d := d) L₀ T₁) (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) (hc₀ : SimplyConnectedSpace L₀)
    (hc₁ : SimplyConnectedSpace L₁)

namespace JoinedByMotion

/-- The motion backwards. -/
theorem symm (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) :
    JoinedByMotion L₀ J₁ T₁ deg₁ J₀ T₀ deg₀ := by
  obtain ⟨hW, hF, hι, hJ, hJ₀, hJ₁, hT₀, hT₁, hs₀, hs₁, hex, hg, hd₀, hd₁, hr₀, hr₁, hf₀, hf₁, hc₀,
    hc₁⟩ := h
  exact ⟨hW.reverse, hF.reverse, hι, hJ.reverse, by simpa, by simpa, by simpa, by simpa, hs₁, hs₀,
    hex, hg.reverse, by simpa, by simpa, hr₁, hr₀, hf₀, hf₁, hc₀, hc₁⟩

/-- **The discs at the start are confined**, with the indices that the degrees give. -/
theorem exists_isConfinedPair (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) :
    HasIndices J₀ L₀ T₀ deg₀ ∧ ∃ (K : Set M) (W : Type) (_ : NormedAddCommGroup W)
      (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W) (e : M → W) (θ : W → W →L[ℝ] ℝ)
      (gα gβ : W → ℝ), IsConfinedPair L₀ T₀ J₀ e θ gα gβ K := by
  obtain ⟨hW, hF, hι, hJ, rfl, rfl, rfl, rfl, hs₀, -, hex, hg, hd₀, -, hr₀, -, -, -, -, _⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hc := (hF.isClosed_image_and hW.isClosed_moving 0).1
  have hsub := hW.inter_subset 0 (mem_insert 0 _)
  have hWW := hW.subset_interior.trans interior_subset
  refine ⟨hs₀.hasIndices (hJ.isTamedPath hF hι hex h01 hs₀)
    (isAlmostComplexPath_complexStructurePath hι) (hg.isPhasedPair 0 h01) hd₀ hr₀, _,
    (hJ.isTamedStructure 0).exists_isConfinedPair hι hs₀ hex (hF.isExactSubset hι h01)
      hW.isClosed_resting hc (hs₀.finite_inter (hW.isCompact.of_isClosed_subset
        (hW.isClosed_resting.inter hc) (hsub.trans hWW))) hW.isCompact fun x y u hu z => hWW ?_⟩
  refine hW.isConfining u hu.isHolomorphicDisk.1 (fun z hz _ => ⟨0, h01, _,
    MultiplicityPositive.stripCoordinate_mem_Icc hz, hu.isHolomorphicDisk.2 z hz⟩) (fun w hw => ?_)
    ⟨⟨Complex.I, by simp⟩, hsub (hu.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hu.right_mem)⟩ z
  exact (le_total 0 (w : ℂ).re).imp (hu.isWhitneyDisk.2.2.1 w hw) fun h =>
    mem_iUnion₂.2 ⟨0, h01, hu.isWhitneyDisk.2.2.2 w hw h⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- Cohomology with signs embeds along the motion. -/
theorem signedInjection (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) (R : Type*) [CommRing R] :
    SignedInjection R J₀ L₀ T₀ deg₀ J₁ L₀ T₁ deg₁ := by
  obtain ⟨hW, hF, hι, hJ, rfl, rfl, rfl, rfl, hs₀, hs₁, hex, hg, hd₀, hd₁, hr₀, hr₁, hf₀, hf₁, hc₀,
    hc₁⟩ := h
  have : T2Space M := hι.1.isEmbedding.t2Space
  obtain ⟨deg, rfl, rfl⟩ : ∃ deg : ℝ → M → ℤ, deg 0 = deg₀ ∧ deg 1 = deg₁ :=
    ⟨fun r => if r = 0 then deg₀ else deg₁, if_pos rfl, if_neg one_ne_zero⟩
  obtain ⟨A, hA⟩ := hW.exists_isComparison hF hι hJ hs₀ hs₁ hex hg hd₀ hd₁ hr₀ hr₁
  exact hA.signedInjection hF hι hJ hs₀ hs₁ hW.isClosed_resting hW.isClosed_moving hex hg hf₀ hf₁ R

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] in
/-- The signed numbers at the start lower the degree. -/
theorem lowersDegree (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) :
    LowersDegree J₀ L₀ T₀ deg₀ := by
  obtain ⟨hi, _, _, _, _, _, _, _, _, _, hc⟩ := h.exists_isConfinedPair
  exact hi.lowersDegree hc.tamedPath.1 hc.finite_inter

/-- **The cohomologies with signs are the same.** -/
theorem sameSignedCohomology (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) (R : Type*)
    [CommRing R] : SameSignedCohomology R J₀ L₀ T₀ deg₀ J₁ L₀ T₁ deg₁ 0 :=
  (h.signedInjection ℤ).sameSignedCohomology (h.symm.signedInjection ℤ) h.lowersDegree
    h.symm.lowersDegree R

end JoinedByMotion

end SeidelSmith
