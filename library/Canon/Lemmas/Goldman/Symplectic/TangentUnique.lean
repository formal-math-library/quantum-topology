/-
The tangent identification of a smooth quotient of representations is unique.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientTangentIdentification

/-!
# Uniqueness of the tangent identification

A smooth quotient of representations of a surface group with minimal infinitesimal centraliser has
exactly one tangent identification.

## Main results

* `Goldman.IsTangentIdentification.unique`: there is at most one.
* `Goldman.IsSmoothQuotient.existsUnique_isTangentIdentification`: there is exactly one.
-/

open groupCohomology LieGroup.ChartCalculus
open scoped ContDiff Manifold

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [SecondCountableTopology G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  {U : Set (π →* G)} {p : U → M}

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
/-- There is at most one tangent identification: every cocycle is the velocity of a curve. -/
theorem IsTangentIdentification.unique
    {Θ Θ' : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
      TangentSpace (𝓡 d) (p φ)} (h : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ)
    (h' : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ') : Θ = Θ' := by
  funext φ
  ext a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π _)).1 inferInstance a
  obtain ⟨c, hc, rfl, hz⟩ := h.exists_curve φ z
  obtain ⟨z₁, hz₁, h₁⟩ := h.exists_cocycle c hc
  obtain ⟨z₂, hz₂, h₂⟩ := h'.exists_cocycle c hc
  obtain rfl : z₁ = z := Subtype.ext (funext fun γ => (hz₁ γ).trans (hz γ).symm)
  obtain rfl : z₂ = z₁ := Subtype.ext (funext fun γ => (hz₂ γ).trans (hz₁ γ).symm)
  exact (one_smul ℝ _).symm.trans ((DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) (1 : ℝ)).trans
    (one_smul ℝ _))

/-- **The tangent identification.**  A smooth quotient of representations of a surface group with
minimal infinitesimal centraliser has exactly one. -/
theorem IsSmoothQuotient.existsUnique_isTangentIdentification {g : ℕ}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃! Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
      TangentSpace (𝓡 d) (p φ), IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ :=
  (hp.exists_isTangentIdentification e B hB hsym hnd hUW).imp fun _ h => ⟨h, fun _ h' => h'.unique h⟩

end Goldman

end
