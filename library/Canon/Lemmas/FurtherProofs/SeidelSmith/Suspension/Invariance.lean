/-
Floer cohomology of graded Lagrangian submanifolds does not change along isotopies.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.GradedPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactIsotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.HamiltonianMotion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection

/-!
# Invariance of Floer cohomology

In a Kähler submanifold of a Hermitian space, an isotopy of graded Lagrangian submanifolds extends
to a Hamiltonian isotopy.  So the Floer cohomologies of the start and of the end with a third
submanifold, for any regular structures, are isomorphic.

## Main results

* `SeidelSmith.isExactSubset_preimage`: closed graded Lagrangian submanifolds.
* `SeidelSmith.exists_isGradedMotion`: the graded exact motion.
* `SeidelSmith.nonempty_discCohomology_equiv`: the isomorphism.
-/

open Set HeegaardFloer EmbeddedKahler Function FurtherTheory.SymplecticKhovanov
open SeidelSmith.StripIndex (IsEndBasis IsPhasedPair degree)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

variable [FiniteDimensional ℂ E] {L₀ L₁ : Set E} {θ₀ : E → ℝ} {f : ℝ → E → E} {θ : E → ℝ → ℝ}

/-- **The members of a graded path are graded.** -/
theorem exists_isGradedLagrangian_member {Y : Set E} (hf : IsGradedPath η (fun _ => Y) L₁ f θ) :
    ∃ ρ : ℝ × E → E, ContDiff ℝ ∞ ρ ∧ (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L₁, ρ (r, f r y) = y) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, IsGradedLagrangian Y η (f r '' L₁) fun y => θ (ρ (r, y)) r := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨ρ, hρ, hρf⟩ := exists_leftInverse hf.isCompact hf.isSubmanifold isClosed_Icc
    (f := fun q : ℝ × E => f q.1 q.2) hf.contDiff hf.injOn fun r hr y hy v hv h => by
      have h1 : HasFDerivAt (f r) _ y :=
        (((hf.contDiff.differentiable (by simp)) (r, y)).hasFDerivAt).comp y
          (hasFDerivAt_prodMk_right r y)
      refine hf.injective_fderiv r hr y hy v (Submodule.subset_span hv) ?_
      rw [h1.fderiv]
      exact h
  obtain ⟨k, hk, hkf⟩ := hf.exact
  refine ⟨ρ, hρ, hρf, fun r hr => ?_⟩
  exact isGradedLagrangian_image (g := fun y => ρ (r, y)) (θ := fun y => θ y r) hf.isCompact
    hf.isSubmanifold (hf.contDiff.comp (contDiff_prodMk_right r))
    (hρ.comp (contDiff_prodMk_right r)) (hρf r hr) (hf.mapsTo r hr)
    (hk.comp (contDiff_prodMk_right r)) (hkf r hr)
    (hf.continuousOn.comp (f := fun y => (y, r)) (by fun_prop) fun y hy => ⟨hy, hr⟩)
    fun y hy => hf.hasSquaredPhase y hy r hr

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The Liouville form restricts as a differential to closed graded Lagrangian submanifolds. -/
theorem isExactSubset_preimage (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (hc₀ : IsClosed L₀) :
    IsExactSubset (d := d) ι (ι ⁻¹' L₀) := by
  obtain ⟨k, hk, hkL⟩ := exists_contDiff_primitive h₀ hc₀
  refine ⟨k ∘ ι, hk.contMDiff.comp hι.1.contMDiff, fun m hm v hv => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) (k ∘ ι) m
      ((fderiv ℝ k (ι m)).comp (differentialAt (d := d) ι m)) :=
    ((hk.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt).comp m
      ((hι.1.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [← hkL _ hm _ (differentialAt_mem_tangent hι hv), derivAt, h1.mfderiv]
  rfl

/-- **Isotopies of graded Lagrangian submanifolds extend to graded exact motions**, along which two
tamed structures are joined. -/
theorem exists_isGradedMotion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : E → W} (hι : IsKahlerEmbedding (d := d) ι)
    (hY : IsRegularFibre G (range ι)) (hη : IsVolumeFormOn (range ι) η)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (hc₀ : IsCompact L₀)
    (hf : IsGradedPath η (fun _ => range ι) L₁ f θ) {K : Set M}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ₀ : IsTamedStructure ι K J₀)
    (hJ₁ : IsTamedStructure ι K J₁)
    (ht₀ : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (ht₁ : ∀ y ∈ L₀ ∩ f 1 '' L₁, tangent L₀ y ⊓ tangent (f 1 '' L₁) y = ⊥) {deg₀ deg₁ : M → ℤ}
    (hd₀ : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree (range ι) (ι x) (tangent L₀ (ι x))
      (θ₀ (ι x)) (tangent L₁ (ι x)) (θ (ι x) 0) (deg₀ x))
    (hd₁ : ∀ x, ι x ∈ L₀ → ∀ y ∈ L₁, f 1 y = ι x → HasMaslovDegree (range ι) (ι x)
      (tangent L₀ (ι x)) (θ₀ (ι x)) (tangent (f 1 '' L₁) (ι x)) (θ y 1) (deg₁ x)) :
    ∃ (F F' : ℝ → M → M) (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (g : ℝ → M → ℝ),
      IsExactMotion (d := d) ι F F' (ι ⁻¹' L₁) ∧ IsTamedFamily ι K J ∧ J 0 = J₀ ∧ J 1 = J₁ ∧
      F 0 '' (ι ⁻¹' L₁) = ι ⁻¹' L₁ ∧ F 1 '' (ι ⁻¹' L₁) = ι ⁻¹' (f 1 '' L₁) ∧
      IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) ∧
      IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁)) ∧ IsCompact (ι ⁻¹' L₀) ∧
      IsCompact (ι ⁻¹' L₁) ∧ IsExactSubset (d := d) ι (ι ⁻¹' L₀) ∧
      IsGradedMotion (pullbackVolume hι η) F (ι ⁻¹' L₀) (ι ⁻¹' L₁) (θ₀ ∘ ι) g ∧
      HasDegrees (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (θ₀ ∘ ι) (g 0) deg₀ ∧
      HasDegrees (d := d) (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁)) (θ₀ ∘ ι) (g 1) deg₁ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ρ, hρ, hρf, hgr⟩ := exists_isGradedLagrangian_member hf
  have himg : f 0 '' L₁ = L₁ := (image_congr hf.zero).trans (image_id L₁)
  have hL₁ := hgr 0 h01
  rw [himg] at hL₁
  -- the motion
  obtain ⟨H, Φ, hΦ, hΦf⟩ := hY.exists_flow_of_isExactPath hf.toIsExactPath
  obtain ⟨k₁, hk₁, hk₁'⟩ := exists_contDiff_primitive hL₁ hf.isCompact.isClosed
  obtain ⟨F, F', hF, hFΦ⟩ := exists_isExactMotion hY hι hΦ hL₁.1 hk₁ hk₁'
  have hs : ∀ r : ℝ, Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hFf : ∀ r, ∀ m, ι m ∈ L₁ → ι (F r m) = f (Real.smoothTransition r) (ι m) := fun r m hm =>
    (hFΦ r m).trans (hΦf _ (hs r) _ hm)
  have hFL : ∀ r, F r '' (ι ⁻¹' L₁) = ι ⁻¹' (f (Real.smoothTransition r) '' L₁) := fun r => by
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨ι m, hm, (hFf r m hm).symm⟩
    · rintro ⟨y, hy, hx⟩
      obtain ⟨m, rfl⟩ := hL₁.1 hy
      exact ⟨m, hy, hι.1.isEmbedding.injective ((hFf r m hy).trans hx)⟩
  -- the structures
  obtain ⟨J, hJ, hJ0, hJ1⟩ := exists_isTamedFamily hι hJ₀ hJ₁
  have hcomp : ∀ {L : Set E}, IsCompact L → L ⊆ range ι → IsCompact (ι ⁻¹' L) := fun h h' =>
    (hι.1.isEmbedding.isInducing.isCompact_preimage_iff h').2 h
  refine ⟨F, F', J, fun r m => θ (ρ (Real.smoothTransition r, ι m)) (Real.smoothTransition r), hF,
    hJ, hJ0, hJ1, ?_, ?_, isStraightPair_preimage hι h₀.2.1 hL₁.2.1 h₀.1 hL₁.1 ht₀,
    isStraightPair_preimage hι h₀.2.1 (hgr 1 h11).2.1 h₀.1 (hgr 1 h11).1 ht₁, hcomp hc₀ h₀.1,
    hcomp hf.isCompact hL₁.1, isExactSubset_preimage hι h₀ hc₀.isClosed, ⟨fun r hr => ?_, ?_⟩, ?_,
    ?_⟩
  · rw [hFL, Real.smoothTransition.zero, himg]
  · rw [hFL, Real.smoothTransition.one]
  · rw [hFL]
    exact isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 (hgr _ (hs r)).2.2.2.2
  · have h1 : ContinuousOn (fun q : ℝ × M => θ (ι q.2) (Real.smoothTransition q.1))
        (Icc 0 1 ×ˢ (ι ⁻¹' L₁)) :=
      hf.continuousOn.comp (f := fun q : ℝ × M => (ι q.2, Real.smoothTransition q.1))
        ((hι.1.contMDiff.continuous.comp continuous_snd).prodMk
          (Real.smoothTransition.continuous.comp continuous_fst)).continuousOn
        fun q hq => ⟨hq.2, hs q.1⟩
    refine h1.congr fun q hq => ?_
    dsimp only
    rw [hFf _ _ hq.2, hρf _ (hs _) _ hq.2]
  · intro x hx
    refine exists_isEndBasis_of_hasMaslovDegree
      (θ₁ := fun y => θ (ρ (Real.smoothTransition 0, y)) (Real.smoothTransition 0)) hι h₀.2.1
      hL₁.2.1 h₀.1 hL₁.1 hx ?_
    have h1 := hρf 0 h01 _ hx.2
    rw [hf.zero _ hx.2] at h1
    simp only [Real.smoothTransition.zero, h1]
    exact hd₀ x hx.1 hx.2
  · rintro x ⟨hx, y, hy, hyx⟩
    refine exists_isEndBasis_of_hasMaslovDegree
      (θ₁ := fun y => θ (ρ (Real.smoothTransition 1, y)) (Real.smoothTransition 1)) hι h₀.2.1
      (hgr 1 h11).2.1 h₀.1 (hgr 1 h11).1 ⟨hx, y, hy, hyx⟩ ?_
    have h1 := hρf 1 h11 _ hy
    rw [hyx] at h1
    simp only [Real.smoothTransition.one, h1]
    exact hd₁ x hx y hy hyx

/-- **Floer cohomology does not change along isotopies of graded Lagrangian submanifolds.** -/
theorem nonempty_discCohomology_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : E → W} (hι : IsKahlerEmbedding (d := d) ι)
    (hY : IsRegularFibre G (range ι)) (hη : IsVolumeFormOn (range ι) η)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (hc₀ : IsCompact L₀)
    (hf : IsGradedPath η (fun _ => range ι) L₁ f θ) {K : Set M} (hK : IsCompact K)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ₀ : IsTamedStructure ι K J₀)
    (hJ₁ : IsTamedStructure ι K J₁)
    (ht₀ : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (ht₁ : ∀ y ∈ L₀ ∩ f 1 '' L₁, tangent L₀ y ⊓ tangent (f 1 '' L₁) y = ⊥)
    (hr₀ : IsRegularFor J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁))
    (hr₁ : IsRegularFor J₁ (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁))) {deg₀ deg₁ : M → ℤ}
    (hd₀ : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree (range ι) (ι x) (tangent L₀ (ι x))
      (θ₀ (ι x)) (tangent L₁ (ι x)) (θ (ι x) 0) (deg₀ x))
    (hd₁ : ∀ x, ι x ∈ L₀ → ∀ y ∈ L₁, f 1 y = ι x → HasMaslovDegree (range ι) (ι x)
      (tangent L₀ (ι x)) (θ₀ (ι x)) (tangent (f 1 '' L₁) (ι x)) (θ y 1) (deg₁ x)) (k : ℤ) :
    Nonempty (DiscCohomology J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ k ≃ₗ[ZMod 2]
      DiscCohomology J₁ (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁)) deg₁ k) := by
  obtain ⟨F, F', J, g, hF, hJ, hJ0, hJ1, hF0, hF1, hs₀, hs₁, hc, hc', hex, hg, hdeg₀, hdeg₁⟩ :=
    exists_isGradedMotion hι hY hη h₀ hc₀ hf hJ₀ hJ₁ ht₀ ht₁ hd₀ hd₁
  exact hF.nonempty_linearEquiv hι hK hJ hJ0 hJ1 hF0 hF1 hs₀ hs₁ hc hc' hex hg hdeg₀ hdeg₁ hr₀ hr₁ k

end SeidelSmith
