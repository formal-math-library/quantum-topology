import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Steps
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids

/-!
# Regular pairs exist

Two graded Lagrangian products of spheres in a regular fibre have a regular pair, on every manifold
that is embedded onto the fibre.

## Main results

* `SeidelSmith.exists_isRegularPair_of_range_eq`: regular pairs can be carried from one manifold
  that is embedded onto the fibre to another one.
* `SeidelSmith.exists_isPairOf`: regular pairs exist.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function HeegaardFloer Module Set
open HeegaardFloer.ModuliTransport (isAlmostComplexPath_of_intertwines mfderiv_injective)
open HeegaardFloer.NearlySymmetricTransport (transport intertwines_transport)
open SymplecticKhovanov (IsSpherePower)
open scoped ContDiff Manifold

namespace SeidelSmith

/-- Products of spheres are compact. -/
theorem isCompact_of_isSpherePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {L : Set E} (h : IsSpherePower n L) : IsCompact L := by
  obtain ⟨f, g, hf, -, hb, -⟩ := h
  rw [← hb.image_eq]
  exact (isCompact_univ_pi fun _ => isCompact_sphere 0 1).image hf.continuous

/-- The image of a preimage, for maps over a third set. -/
theorem image_preimage_of_comp_eq {X X' E : Type*} {e : X → X'} (hs : Surjective e) {ι : X → E}
    {ι' : X' → E} (he : ∀ p, ι' (e p) = ι p) (L : Set E) : e '' (ι ⁻¹' L) = ι' ⁻¹' L := by
  rw [← show ι' ∘ e = ι from funext he, preimage_comp, image_preimage_eq _ hs]

section Copy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E}
  {ι' : M' → E} {Y L₀ L₁ : Set E} {a₀ a₁ : E → ℝ} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
  {deg' : M' → ℤ}

/-- **Regular pairs can be carried** from one manifold that is embedded onto `Y` to another one. -/
theorem exists_isRegularPair_of_range_eq (hι : IsKahlerEmbedding (d := d) ι) (hr : range ι = Y)
    (h' : IsRegularPair Y L₀ a₀ L₁ a₁ ι' J' deg') :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M),
      (∀ p, ι' (e p) = ι p) ∧ IntertwinesOn e univ J J' ∧
        IsRegularPair Y L₀ a₀ L₁ a₁ ι J (deg' ∘ e) := by
  have hι' := h'.isKahlerEmbedding
  have hr' := h'.range_eq
  obtain ⟨K', hK', hJ'⟩ := h'.isTamedStructure
  obtain ⟨e, he⟩ := exists_diffeomorph_restriction hι hι' (g := id) (g' := id) contDiff_id
    contDiff_id (hr ▸ hr' ▸ mapsTo_id _) (hr ▸ hr' ▸ mapsTo_id _) (fun _ => rfl) fun _ => rfl
  have hJ : IntertwinesOn e univ (transport e.symm J') J' := fun s _ p _ v =>
    ((intertwines_transport e.symm J').symm s p v).symm
  have hac := isAlmostComplexPath_of_intertwines (intertwines_transport e.symm J')
    hJ'.isAlmostComplexPath
  have hd : ∀ (p : M) (v : Fin d → ℂ), differentialAt (d := d) ι' (e p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v) = differentialAt ι p v := fun p v => by
    have h1 : ι' ∘ e = ι := funext he
    have h2 := mfderiv_comp p ((hι'.1.contMDiff (e p)).mdifferentiableAt (by simp))
      (e.mdifferentiable (by simp) p)
    rw [h1] at h2
    exact (DFunLike.congr_fun h2 v).symm
  refine ⟨e, transport e.symm J', he, hJ, ⟨hι, hr, ⟨e ⁻¹' K',
    e.toHomeomorph.isClosedEmbedding.isCompact_preimage hK', hac, fun s hs p v hv => ?_,
    fun s hs p hp => ?_⟩, h'.inf_eq_bot, ?_, fun x hx₀ hx₁ => ?_⟩⟩
  · have h1 := hJ'.pos s hs (e p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v) fun h =>
      hv (mfderiv_injective e p (h.trans (map_zero _).symm))
    have h2 := hd p (transport e.symm J' s p v)
    rw [← hJ s hs p trivial v] at h2
    unfold inducedForm at h1 ⊢
    rwa [hd, h2] at h1
  · refine ContinuousLinearMap.ext fun v => hι.1.isImmersion.injective_mfderiv (by simp) p ?_
    have h2 := hd p (transport e.symm J' s p v)
    rw [← hJ s hs p trivial v, hJ'.eq_complexStructure s hs (e p) hp] at h2
    exact h2.symm.trans ((hι'.2.2 _ _).trans ((congrArg _ (hd p v)).trans (hι.2.2 p v).symm))
  · refine isRegularFor_of_image e isOpen_univ hJ hac hJ'.isAlmostComplexPath
      (fun _ _ _ _ _ _ _ _ => trivial) ?_
    have him : ∀ L : Set E, e '' (ι ⁻¹' L) = ι' ⁻¹' L := image_preimage_of_comp_eq e.surjective he
    rw [him, him]
    exact h'.isRegularFor
  · have h1 := h'.hasMaslovDegree (e x)
    rw [he] at h1
    exact h1 hx₀ hx₁

end Copy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d n : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y A B B' : Set E} {a b b' : E → ℝ}

/-- Joined submanifolds are graded Lagrangian submanifolds. -/
theorem isGradedLagrangian_of_areJoined (h : AreJoined η (fun _ => Y) B b B' b') :
    IsGradedLagrangian Y η B' b' := by
  obtain ⟨f, θ, hf, hθ, -⟩ := h.symm
  exact hf.isGradedLagrangian hθ

variable {W T : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E}

/-- **Data for Floer cohomology give regular pairs** on every manifold that is embedded onto the
fibre. -/
theorem exists_isSpherePair (hY : IsRegularFibre G Y) (hdn : d = 2 * n)
    (hι : IsKahlerEmbedding (d := d) ι) (hr : range ι = Y) (D : FloerData Y η A a B b)
    (hsA : IsSpherePower n A) (hsB : IsSpherePower n B) :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ D.M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
      (b' : E → ℝ) (deg : D.M → ℤ), (∀ p, D.ι (e p) = ι p) ∧ IntertwinesOn e univ J D.J ∧
        AreJoined η (fun _ => Y) B b (D.flow 1 '' B) b' ∧
          IsSpherePair n η A a (D.flow 1 '' B) b' ι J (deg ∘ e) ∧
            ∀ (x : D.Generator) (i : ℤ), D.HasDegree x i ↔ deg x.1 = i := by
  have hB := D.isGradedLagrangian_snd
  have hcB := isCompact_of_isSpherePower hsB
  obtain ⟨k, hk, hkB⟩ := exists_contDiff_primitive hB hcB.isClosed
  have hBp : IsExactPath d (fun _ => Y) B fun _ => id := ⟨hcB, hB.2.1, contDiff_snd, fun _ _ => rfl,
    fun _ _ => hB.1, fun _ _ => injOn_id _, fun _ _ y _ v _ hv => by simpa using hv, fun _ => k,
    hk.comp contDiff_snd, fun _ _ y hy v hv => by simp [hkB y hy v hv]⟩
  obtain ⟨b', deg, hj, hp, hdeg⟩ := exists_isRegularPair hY D hBp
  obtain ⟨e, J, he, hJ, hp'⟩ := exists_isRegularPair_of_range_eq hι hr hp
  refine ⟨e, J, b', deg, he, hJ, hj, ?_, hdeg⟩
  subst hr
  exact ⟨hp', hdn, D.isVolumeFormOn, D.isGradedLagrangian_fst, isGradedLagrangian_of_areJoined hj,
    hsA, isSpherePower_of_areJoined hj hsB⟩

/-- **Regular pairs exist.** -/
theorem exists_isPairOf (hY : IsRegularFibre G Y) (hd : finrank ℂ E = d + finrank ℂ W)
    (hdn : d = 2 * n) [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] (hι : IsKahlerEmbedding (d := d) ι)
    (hr : range ι = Y) (hη : IsVolumeFormOn Y η) (hA : IsGradedLagrangian Y η A a)
    (hB : IsGradedLagrangian Y η B b) (hsA : IsSpherePower n A) (hsB : IsSpherePower n B)
    (v : E → T) : ∃ P, IsPairOf n η Y A a B b v P := by
  have hcA := isCompact_of_isSpherePower hsA
  obtain ⟨D⟩ := nonempty_floerData hY hd hι hr hη hA hB hcA (isCompact_of_isSpherePower hsB)
    fun L θ hL hcL ht => by
      subst hr
      exact exists_isRegularPath hι hA hL hcA hcL ht
  obtain ⟨e, J, b', deg, -, -, hj, hp, -⟩ := exists_isSpherePair hY hdn hι hr D hsA hsB
  exact ⟨_, .mk hr hj hp⟩

end SeidelSmith
