import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps

/-!
# Embeddings of Kähler submanifolds

A holomorphic map of Hermitian spaces that takes one Kähler submanifold into another, and has a
smooth left inverse there, restricts to a holomorphic embedding of the manifolds.

## Main results

* `SeidelSmith.exists_isSmoothEmbedding_restriction`
-/

open EmbeddedKahler Function HeegaardFloer Manifold Set
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {m d : ℕ} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι' : Z → E} {ι : X → F}

/-- **Holomorphic embeddings of the ambient spaces restrict** to the submanifolds. -/
theorem exists_isSmoothEmbedding_restriction (hι' : IsKahlerEmbedding (d := m) ι')
    (hι : IsKahlerEmbedding (d := d) ι) {s : E → F} (hs : ContDiff ℝ ∞ s) (hsd : Differentiable ℂ s)
    (hr : ∀ ζ, s (ι' ζ) ∈ range ι) {O : Set F} (hO : IsOpen O) {g : F → E} (hg : ContDiffOn ℝ ∞ g O)
    (h : ∀ ζ, s (ι' ζ) ∈ O ∧ g (s (ι' ζ)) = ι' ζ) :
    ∃ j : C(Z, X), (∀ ζ, ι (j ζ) = s (ι' ζ)) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j ∧
      IntertwinesPaths j (complexStructurePath (d := m) Z) (complexStructurePath (d := d) X) := by
  choose j hj using hr
  have h1 : ι ∘ j = s ∘ ι' := funext hj
  have h2 : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, F) ∞ (ι ∘ j) :=
    h1 ▸ hs.contMDiff.comp hι'.1.contMDiff
  have hjc : Continuous j := hι.1.isEmbedding.continuous_iff.2 h2.continuous
  have hjs : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j :=
    (ContMDiff.iff_comp_isImmersion hι.1.isImmersion).2 ⟨hjc, h2⟩
  have hd : ∀ ζ (v : Fin m → ℂ), differentialAt ι (j ζ)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ v) =
        fderiv ℝ s (ι' ζ) (differentialAt ι' ζ v) := fun ζ v => by
    rw [← differentialAt_comp hι' hs]
    have h3 := mfderiv_comp ζ ((hι.1.contMDiff (j ζ)).mdifferentiableAt (by simp))
      ((hjs ζ).mdifferentiableAt (by simp))
    rw [h1] at h3
    exact (DFunLike.congr_fun h3 v).symm
  refine ⟨⟨j, hjc⟩, hj, ⟨isImmersion_of_injective_mfderiv (by simp) hjs fun ζ => ?_, ?_⟩,
    fun t _ ζ v => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 : HasFDerivAt g (fderiv ℝ g (s (ι' ζ))) (s (ι' ζ)) :=
      ((hg.contDiffAt (hO.mem_nhds (h ζ).1)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt s (fderiv ℝ s (ι' ζ)) (ι' ζ) :=
      (hs.differentiable (by simp) (ι' ζ)).hasFDerivAt
    have h5 := ((hι'.1.contMDiff ζ).mdifferentiableAt (by simp)).hasMFDerivAt
    have h6 : HasFDerivAt (g ∘ s) ((fderiv ℝ g (s (ι' ζ))).comp (fderiv ℝ s (ι' ζ))) (ι' ζ) :=
      h3.comp _ h4
    have h8 := hasMFDerivAt_unique ((h6.hasMFDerivAt.comp ζ h5).congr_of_eventuallyEq
      (.of_forall fun ζ => (h ζ).2.symm)) h5
    have h7 : fderiv ℝ s (ι' ζ) (differentialAt ι' ζ v) = 0 :=
      (hd ζ v).symm.trans ((congrArg (differentialAt ι (j ζ)) hv).trans (map_zero _))
    refine (injective_iff_map_eq_zero _).1 (hι'.1.isImmersion.injective_mfderiv (by simp) ζ) v ?_
    refine (ContinuousLinearMap.ext_iff.1 h8 v).symm.trans ?_
    exact (congrArg (fderiv ℝ g (s (ι' ζ))) h7).trans (map_zero _)
  · have h3 : Continuous fun x : ι ⁻¹' O => g (ι x) := hg.continuousOn.comp_continuous
      (hι.1.contMDiff.continuous.comp continuous_subtype_val) fun x => x.2
    have h4 : ∀ ζ, j ζ ∈ ι ⁻¹' O := fun ζ => by
      rw [mem_preimage, hj]
      exact (h ζ).1
    have h5 : Topology.IsEmbedding fun ζ => (⟨j ζ, h4 ζ⟩ : ι ⁻¹' O) :=
      .of_comp (hjc.subtype_mk h4) h3 (by
        convert hι'.1.isEmbedding using 1
        ext1 ζ
        simp only [comp_apply, hj, (h ζ).2])
    exact Topology.IsEmbedding.subtypeVal.comp h5
  · refine hι.1.isImmersion.injective_mfderiv (by simp) _ ?_
    have h3 : fderiv ℝ s (ι' ζ) = (fderiv ℂ s (ι' ζ)).restrictScalars ℝ :=
      ((hsd (ι' ζ)).hasFDerivAt.restrictScalars ℝ).fderiv
    refine (hd ζ _).trans (Eq.trans ?_ (hι.2.2 _ _).symm)
    refine Eq.trans ?_ (congrArg (Complex.I • ·) (hd ζ v)).symm
    rw [h3]
    exact (congrArg (fderiv ℂ s (ι' ζ)) (hι'.2.2 ζ v)).trans (map_smul _ _ _)

end SeidelSmith
