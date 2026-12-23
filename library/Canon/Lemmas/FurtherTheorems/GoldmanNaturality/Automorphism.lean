/-
Automorphisms of a surface group acting on a smooth quotient of representations.
-/
import Canon.Lemmas.FurtherTheory.Goldman.VelocityCocycle
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.PairingForm
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.PairingSign
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Automorphisms acting on a smooth quotient of representations

Composition with the inverse of an automorphism of the surface group descends to a diffeomorphism of
a smooth quotient of representations.  It pulls the form of Atiyah, Bott and Goldman back to the
form times the sign by which the automorphism acts on second homology.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_diffeomorph_comp_inv`
* `FurtherTheorems.GoldmanNaturality.pullbackTwoForm_comp_inv`
-/

open CategoryTheory Goldman StatementNotions
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]

/-- Composition with the inverse of an automorphism descends to a diffeomorphism. -/
theorem exists_diffeomorph_comp_inv {π : Type} [Group π] {U : Set (π →* G)} {p : U → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) {g : ℕ} (e : π ≃* SurfaceGroup g)
    (hU : ∀ α : MulAut π, ∀ φ ∈ U, φ.comp (α⁻¹ : MulAut π).toMonoidHom ∈ U) (α : MulAut π) :
    ∃ F : M ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ M, ∀ φ : U, F (p φ) = p ⟨_, hU α φ.1 φ.2⟩ := by
  have h := fun α : MulAut π => exists_contMDiff_quotientMap hp hp e
    (fun φ : U => ⟨_, hU α φ.1 φ.2⟩)
    (fun φ ψ hφ => by
      obtain ⟨k, hk⟩ := (hp.eq_iff φ ψ).1 hφ
      exact (hp.eq_iff _ _).2
        ⟨k, congrArg (fun χ : π →* G => χ.comp (α⁻¹ : MulAut π).toMonoidHom) hk⟩)
    (fun _ _ hρ γ => hρ ((α⁻¹ : MulAut π) γ))
  choose f hf hfp using h
  have hinv : ∀ α, Function.LeftInverse (f α⁻¹) (f α) := fun α m => by
    obtain ⟨φ, rfl⟩ := hp.surjective m
    rw [hfp, hfp]
    exact congrArg p (Subtype.ext (MonoidHom.ext fun γ => by simp))
  have hinv' := hinv α⁻¹
  rw [inv_inv] at hinv'
  exact ⟨⟨⟨f α, f α⁻¹, hinv α, hinv'⟩, hf α, hf α⁻¹⟩, hfp α⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S}
  {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {w : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The sign of the pullback.**  The form of Atiyah, Bott and Goldman is pulled back by the action
of an automorphism to itself times the sign of the automorphism on second homology. -/
theorem pullbackTwoForm_comp_inv {m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G}
    (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS m.form p w)
    (hc : ∀ c, IsFundamentalGroupCycle oS x c →
      c ∈ groupHomology.cycles₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ))
    {α : MulAut (FundamentalGroup S x)ᵐᵒᵖ} {s : ℤ} (hs : s * s = 1)
    (hα : groupHomology.map (MulEquiv.toMonoidHom α) (groupHomology.trivialResHom _) 2 =
      s • 𝟙 (groupHomology (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) 2))
    (hU : ∀ φ ∈ U, φ.comp (α⁻¹ : MulAut _).toMonoidHom ∈ U) {f : M → M}
    (hf : ContMDiff (𝓡 d) (𝓡 d) ∞ f) (hfp : ∀ φ : U, f (p φ) = p ⟨_, hU φ.1 φ.2⟩) :
    Manifold.pullbackTwoForm (𝓡 d) (𝓡 d) f w = s • w := by
  refine pullbackTwoForm_eq_zsmul hw hw (F := fun φ => ⟨_, hU φ.1 φ.2⟩) hf hfp s
    (fun a ⟨t, ht, h⟩ => ⟨t, ht, fun γ => h ((α⁻¹ : MulAut _) γ)⟩) fun c hcf a b hab ha hb => ?_
  have h := cupPairing_comp_inv 𝓘(ℝ, E) (φ := (a 0).1) m.adjoint_invariant α s
    (mapDomain_sub_zsmul_mem_boundaries₂ α s hα (hc c hcf))
    (fun γ δ => (FurtherTheory.velocity_mul ha.contMDiffAt γ δ).trans (add_comm _ _))
    (fun γ δ => ((FurtherTheory.velocity_mul hb.contMDiffAt γ δ).trans (add_comm _ _)).trans
      (by rw [← hab]))
  rw [← h, smul_smul, hs, one_smul]
  rfl

end FurtherTheorems.GoldmanNaturality
