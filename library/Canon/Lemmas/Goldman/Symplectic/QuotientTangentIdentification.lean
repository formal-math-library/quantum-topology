/-
The identification of the tangent spaces of a smooth quotient of representations with cohomology.
-/
import Canon.Goldman.TangentIdentification
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.WittenVolume.CentralLocus
import Canon.Lemmas.Goldman.Representation.CurveLift

/-!
# The tangent identification of a smooth quotient

A smooth quotient of representations of a surface group with minimal infinitesimal centraliser
carries a tangent identification: its tangent spaces are the first cohomology, read through
velocities of curves.  In a compact connected Lie group with finite centre this applies to the
representations with central centraliser.

## Main results

* `Goldman.IsSmoothQuotient.exists_isTangentIdentification`: the identification.
* `Goldman.exists_isTangentIdentification_centralLocus`: the manifold of classes with central
  centraliser, with its tangent identification.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff
open groupCohomology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}

omit [T2Space G] in
/-- A smooth quotient of representations with minimal infinitesimal centraliser has a tangent
identification. -/
theorem IsSmoothQuotient.exists_isTangentIdentification {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    {U : Set (π →* G)}
    {p : U → M} (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (e : π ≃* SurfaceGroup g)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃ Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
        TangentSpace (𝓡 d) (p φ),
      IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ := by
  choose Θ hΘ using fun φ => hp.exists_linearEquiv_H1 e B hB hsym hnd hUW φ
  refine ⟨Θ, ⟨hp, hp.exists_curve_of_cocycle, fun c hc => ?_⟩⟩
  obtain ⟨u, hu, hd⟩ := hΘ (c 0) c 0 hc rfl 1
  refine ⟨u, fun γ => (hu γ).trans
      (velocity_eq_rightLogDeriv (c := fun t => (c t).1) γ (hc γ)).symm, ?_⟩
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ c) 0 :=
    hp.mdifferentiableAt_comp e B hB hsym hnd hUW hc
  refine hm.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  exact hd.trans (one_smul ℝ _).symm

/-- In a compact connected Lie group with finite centre the classes of the representations of a
surface group with central centraliser form a manifold whose tangent spaces are the first
cohomology. -/
theorem exists_isTangentIdentification_centralLocus [CompactSpace G] [ConnectedSpace G]
    [Finite (Subgroup.center G)] (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    {d : ℕ} (hd : d = (2 * g - 2) * Module.finrank ℝ E) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M)
      (p : centralLocus π G → M), IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) (centralLocus π G) p ∧
        ∃ Θ : ∀ φ : centralLocus π G,
            H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
              TangentSpace (𝓡 d) (p φ),
          IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) (centralLocus π G) p Θ := by
  obtain ⟨⟨M, i₁, i₂, i₃, i₄, p, hp⟩, -⟩ :=
    exists_isSmoothQuotient_centralLocus e B hB hsym hnd hd
  exact ⟨M, i₁, i₂, i₃, i₄, p, hp,
    hp.exists_isTangentIdentification e B hB hsym hnd centralLocus_subset_minimal⟩

end Goldman
