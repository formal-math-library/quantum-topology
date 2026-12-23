import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath

/-!
# Families of maps of a submanifold that are exact for potentials

## Main results

* `SeidelSmith.exists_isPotentialPath`: a smooth family of embeddings of a compact submanifold gives
  a path of submanifolds that starts with the first of the images.
-/

open Set Function EmbeddedKahler FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {E₀ E : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} {L : Set E₀}
  {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {Ξ : ℝ → E₀ → E} {k : ℝ → E₀ → ℝ}

/-- **Families of embeddings.**  The images of a compact submanifold under a family of embeddings
that are exact for the potentials form a path of submanifolds. -/
theorem exists_isPotentialPath (hc : IsCompact L) (hL : HigherBord.IsSubmanifold d L)
    (hΞ : ContDiff ℝ ∞ (uncurry Ξ)) (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (Ξ r) L (F r))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (Ξ r) L)
    (himm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x, fderiv ℝ (Ξ r) x v = 0 → v = 0)
    (hk : ContDiff ℝ ∞ (uncurry k)) (hexact : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v ∈ tangent L x,
      potentialForm (Φ r) (Ξ r x) (fderiv ℝ (Ξ r) x v) = fderiv ℝ (k r) x v) :
    ∃ f : ℝ → E → E, IsPotentialPath d F Φ (Ξ 0 '' L) f ∧ ∀ r, ∀ x ∈ L, f r (Ξ 0 x) = Ξ r x := by
  have : FiniteDimensional ℝ E₀ := FiniteDimensional.complexToReal E₀
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hΞd := differentiable_of_uncurry hΞ
  obtain ⟨ρ, hρ, hρ'⟩ := exists_leftInverse (P := ℝ) (A := {0}) hc hL isClosed_singleton hΞ
    (fun r hr => by obtain rfl := hr; exact hinj 0 h0) fun r hr x hx v hv h => by
      obtain rfl := hr
      refine himm 0 h0 x hx v (Submodule.subset_span hv) ?_
      rw [← h]
      exact fderiv_section (hΞ.differentiable (by simp) _) v
  let Λ : E → E₀ := fun y => ρ (0, y)
  have hΛ : ContDiff ℝ ∞ Λ := hρ.comp (contDiff_const.prodMk contDiff_id)
  have hΛd := hΛ.differentiable (by simp)
  have hinv : ∀ x ∈ L, Λ (Ξ 0 x) = x := hρ' 0 rfl
  obtain ⟨hS, hT⟩ := isSubmanifold_image hc hL (f := Ξ 0) (hΞ.comp (contDiff_prodMk_right 0))
    (hinj 0 h0) (himm 0 h0)
  -- the tangent vectors of the image
  have hvec : ∀ x ∈ L, ∀ v ∈ tangent (Ξ 0 '' L) (Ξ 0 x), ∃ w ∈ tangent L x,
      fderiv ℝ Λ (Ξ 0 x) v = w ∧ fderiv ℝ (Ξ 0) x w = v := fun x hx v hv => by
    rw [hT x hx] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, hw, ?_, rfl⟩
    have h1 := fderiv_apply_eq_of_eqOn (f := Λ ∘ Ξ 0) (g := id)
      ((hΛd _).comp x (hΞd 0 x)) differentiableAt_id hinv hx hw
    rwa [fderiv_comp x (hΛd _) (hΞd 0 x), fderiv_id] at h1
  have hder : ∀ r, ∀ x ∈ L, HasFDerivAt (fun y => Ξ r (Λ y))
      ((fderiv ℝ (Ξ r) x).comp (fderiv ℝ Λ (Ξ 0 x))) (Ξ 0 x) := fun r x hx => by
    have h1 := (hΞd r (Λ (Ξ 0 x))).hasFDerivAt.comp (Ξ 0 x) (hΛd (Ξ 0 x)).hasFDerivAt
    rwa [hinv x hx] at h1
  have hf : ∀ r, ∀ x ∈ L, Ξ r (Λ (Ξ 0 x)) = Ξ r x := fun r x hx => by rw [hinv x hx]
  refine ⟨fun r y => Ξ r (Λ y), ⟨hc.image (hΞd 0).continuous, hS, ?_, ?_, ?_, ?_, ?_,
    fun r y => k r (Λ y), ?_, ?_⟩, hf⟩
  · exact hΞ.comp (contDiff_fst.prodMk (hΛ.comp contDiff_snd))
  · rintro _ ⟨x, hx, rfl⟩
    exact hf 0 x hx
  · rintro r hr _ ⟨x, hx, rfl⟩
    simpa only [hf r x hx] using hmaps r hr hx
  · rintro r hr _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [hf r x hx, hf r z hz] at h
    rw [hinj r hr hx hz h]
  · rintro r hr _ ⟨x, hx, rfl⟩ v hv h
    obtain ⟨w, hw, h1, rfl⟩ := hvec x hx v hv
    rw [(hder r x hx).fderiv, ContinuousLinearMap.comp_apply, h1] at h
    rw [himm r hr x hx w hw h, map_zero]
  · exact hk.comp (contDiff_fst.prodMk (hΛ.comp contDiff_snd))
  · rintro r hr _ ⟨x, hx, rfl⟩ v hv
    obtain ⟨w, hw, h1, rfl⟩ := hvec x hx v hv
    have h2 := (differentiable_of_uncurry hk r (Λ (Ξ 0 x))).hasFDerivAt.comp (Ξ 0 x)
      (hΛd (Ξ 0 x)).hasFDerivAt
    rw [hinv x hx] at h2
    have h3 : fderiv ℝ (fun y => k r (Λ y)) (Ξ 0 x) = _ := h2.fderiv
    rw [h3, (hder r x hx).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      h1, hf r x hx]
    exact hexact r hr x hx w hw

end SeidelSmith
