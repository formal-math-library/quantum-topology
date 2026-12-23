/-
The tangent space of a quotient manifold of representations as first cohomology.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientTangent
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Analysis.RCLike.Basic

/-!
# The tangent space of a quotient of representations

The differential of the projection to a smooth quotient identifies the first cohomology of the
group in the adjoint representation with the tangent space of the quotient.

## Main results

* `Goldman.IsSmoothQuotient.exists_linearEquiv_H1_of_fixed`: the identification.
* `Goldman.IsSmoothQuotient.exists_linearEquiv_H1`: the case of minimal infinitesimal centraliser.
* `Goldman.IsSmoothQuotient.mdifferentiableAt_comp`: the projection is differentiable on curves.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M] {U : Set (π →* G)} {p : U → M}
  [SecondCountableTopology G] [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M] [T2Space M]

variable {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) (hUZ : U ⊆ centralizerLocus G π Z)
  (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p)

include e B hB hsym hnd hZ hUZ hp in
/-- **The tangent space of the quotient is the first cohomology**, at points whose infinitesimal
centraliser is a subspace of the centre. -/
theorem IsSmoothQuotient.exists_linearEquiv_H1_of_fixed (φ : U) :
    ∃ Θ : H1 (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1)) ≃ₗ[𝕜]
        TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p φ),
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
        (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
        ∃ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1)),
          (∀ γ, u γ = rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) ∧
          @id (EuclideanSpace 𝕜 (Fin d)) (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
              (fun q => p (ρ q)) y v) =
            @id (EuclideanSpace 𝕜 (Fin d)) (Θ (H1π _ u)) := by
  obtain ⟨n, V, ψ, x, hψ, rfl⟩ := hp.exists_parametrization_of_fixed e B hB hsym hnd hZ hUZ φ
  set ρR := Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp (ψ x).1) with hρR
  have hW := hUZ (ψ x).2
  have hcoc : ∀ u : cocycles₁ ρR, ∀ a b : π,
      @id E (u (a * b)) = @id E (u a) + chartAd 𝓘(𝕜, E) ((ψ x).1 a) (@id E (u b)) := fun u a b => by
    have h := (mem_cocycles₁_iff (A := ρR) u).1 u.2 a b
    exact (h.trans (add_comm _ _)).trans
      (congrArg (fun z : E => @id E (u a) + z) (adRepresentation_apply ((ψ x).1 a) (@id E (u b))))
  have hex := fun u : cocycles₁ ρR => hψ.exists_paramVariation_eq_of_fixed e B hB hsym hnd hZ x hW
    (u := fun γ => @id E (u γ)) (hcoc u)
  choose dir hdir using hex
  have huniq : ∀ (u : cocycles₁ ρR) w,
      (∀ γ, paramVariation (E := E) (fun z => (ψ z).1) x w γ = @id E (u γ)) → dir u = w :=
    fun u w hw => sub_eq_zero.1 (hψ.eq_zero_of_paramVariation x _ fun γ => by
      have h1 := hdir u γ
      have h2 := hw γ
      simp only [paramVariation] at h1 h2 ⊢
      rw [map_sub, h1, h2, sub_self])
  let Dz : cocycles₁ ρR →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := dir
      map_add' := fun u v => huniq (u + v) _ fun γ => by
        have h1 := hdir u γ
        have h2 := hdir v γ
        simp only [paramVariation] at h1 h2 ⊢
        rw [map_add, h1, h2]
        rfl
      map_smul' := fun r u => huniq (r • u) _ fun γ => by
        have h1 := hdir u γ
        simp only [paramVariation] at h1 ⊢
        rw [RingHom.id_apply, map_smul, h1]
        rfl }
  let L : cocycles₁ ρR →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) := (projDeriv p ψ x).toLinearMap.comp Dz
  have hback : ∀ w : EuclideanSpace 𝕜 (Fin n), ∃ u : cocycles₁ ρR,
      ∀ γ, @id E (u γ) = paramVariation (E := E) (fun z => (ψ z).1) x w γ := fun w => by
    refine ⟨⟨fun γ => (show GroupLieAlgebra 𝓘(𝕜, E) G from
      paramVariation (E := E) (fun z => (ψ z).1) x w γ), ?_⟩, fun γ => rfl⟩
    refine (mem_cocycles₁_iff (A := ρR) _).2 fun a b => ?_
    refine (hψ.paramVariation_mul x w a b).trans ((add_comm _ _).trans ?_)
    exact congrArg (fun z : E => z + paramVariation (E := E) (fun z => (ψ z).1) x w a)
      (adRepresentation_apply ((ψ x).1 a) _).symm
  have hLs : Surjective L := fun m => by
    obtain ⟨w, hw⟩ := (hp.submersion n V ψ hψ).2 x m
    obtain ⟨u, hu⟩ := hback w
    exact ⟨u, (congrArg (projDeriv p ψ x) (huniq u w fun γ => (hu γ).symm)).trans hw⟩
  have hLk : LinearMap.ker L = LinearMap.ker (H1π ρR).hom := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine Iff.trans ?_ (H1π_eq_zero_iff u).symm
    refine (hp.projDeriv_eq_zero_iff e B hB hsym hnd hZ hUZ hψ x (dir u)).trans ?_
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨show GroupLieAlgebra 𝓘(𝕜, E) G from -X, funext fun γ => ?_⟩
      have h1 := (hdir u γ).symm.trans (hX γ)
      have h2 : LieGroup.adRepresentation 𝓘(𝕜, E) G ((ψ x).1 γ)
          (show GroupLieAlgebra 𝓘(𝕜, E) G from -X) -
          (show GroupLieAlgebra 𝓘(𝕜, E) G from -X) = u γ := by
        rw [adRepresentation_apply]
        refine Eq.trans ?_ h1.symm
        show chartAd 𝓘(𝕜, E) ((ψ x).1 γ) (-X) - -X = X - chartAd 𝓘(𝕜, E) ((ψ x).1 γ) X
        rw [map_neg]
        abel
      rw [d₀₁_hom_apply]
      exact h2
    · rintro ⟨Y, hY⟩
      refine ⟨-@id E Y, fun γ => ?_⟩
      have h1 := congrFun hY γ
      rw [d₀₁_hom_apply] at h1
      have h2 : chartAd 𝓘(𝕜, E) ((ψ x).1 γ) (@id E Y) - @id E Y = @id E (u γ) :=
        ((congrArg (fun z : E => z - @id E Y)
            (adRepresentation_apply ((ψ x).1 γ) (@id E Y))).symm).trans h1
      rw [hdir u γ, map_neg]
      refine h2.symm.trans ?_
      abel
  have hπs : Surjective (H1π ρR).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance
  let Θ : H1 ρR ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    ((LinearMap.quotKerEquivOfSurjective (H1π ρR).hom hπs).symm.trans
      (Submodule.quotEquivOfEq _ _ hLk.symm)).trans (LinearMap.quotKerEquivOfSurjective L hLs)
  have hΘ : ∀ u : cocycles₁ ρR, Θ (H1π ρR u) = L u := fun u => by
    have h1 : (LinearMap.quotKerEquivOfSurjective (H1π ρR).hom hπs).symm (H1π ρR u) =
        Submodule.Quotient.mk u := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [Θ, LinearEquiv.trans_apply, h1]
    rfl
  refine ⟨Θ, fun {P} _ _ ρ y hρ hy v => ?_⟩
  obtain ⟨w, hw⟩ := hψ.exists_paramVariation_eq_of_fixed e B hB hsym hnd hZ x hW
    (u := fun γ => rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) fun a b => by
      show rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 (a * b)) y v = _
      rw [rightLogDeriv_map_mul 𝓘(𝕜, E) (ρ := fun q => (ρ q).1) hρ, hy]
      rfl
  obtain ⟨u, hu⟩ := hback w
  refine ⟨u, fun γ => (hu γ).trans (hw γ), ?_⟩
  refine ((hp.mfderiv_proj_eq e hψ hρ x hy).2 v w hw).trans ?_
  refine Eq.trans ?_ (hΘ u).symm
  exact congrArg (projDeriv p ψ x) (huniq u w fun γ => (hu γ).symm).symm

omit [SecondCountableTopology G] in
include e B hB hsym hnd hZ hUZ hp in
/-- The projection of a smooth curve of representations is differentiable. -/
theorem IsSmoothQuotient.mdifferentiableAt_comp_of_fixed {c : 𝕜 → U}
    (hc : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c t).1 γ) 0) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p ∘ c) 0 := by
  obtain ⟨n, V, ψ, x, hψ, hx⟩ :=
    hp.exists_parametrization_of_fixed e B hB hsym hnd hZ hUZ (c 0)
  exact (hp.mfderiv_proj_eq e hψ (ρ := c) hc x hx.symm).1.mdifferentiableAt (by simp)

omit [SecondCountableTopology G] in
include e B hB hsym hnd in
/-- The projection of a smooth curve is differentiable, at minimal infinitesimal centraliser. -/
theorem IsSmoothQuotient.mdifferentiableAt_comp
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) {c : 𝕜 → U}
    (hc : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c t).1 γ) 0) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p ∘ c) 0 := by
  rw [minimalInfinitesimalCentralizer_eq] at hUW
  exact hp.mdifferentiableAt_comp_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _) hUW
      hc

include e B hB hsym hnd in
/-- The tangent space of the quotient is the first cohomology, at points with minimal
infinitesimal centraliser. -/
theorem IsSmoothQuotient.exists_linearEquiv_H1
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)
    (hp : IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p) (φ : U) :
    ∃ Θ : H1 (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1)) ≃ₗ[𝕜]
        TangentSpace 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) (p φ),
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
        (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
        ∃ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1)),
          (∀ γ, u γ = rightLogDeriv 𝓘(𝕜, E) (fun q => (ρ q).1 γ) y v) ∧
          @id (EuclideanSpace 𝕜 (Fin d)) (mfderiv 𝓘(𝕜, P) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
              (fun q => p (ρ q)) y v) =
            @id (EuclideanSpace 𝕜 (Fin d)) (Θ (H1π _ u)) := by
  rw [minimalInfinitesimalCentralizer_eq] at hUW
  exact hp.exists_linearEquiv_H1_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _) hUW φ

end Goldman
