/-
The differential of a quotient of representations as a linear map of functions on the group.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Manifold.LieGroupModel

/-!
# The differential of a quotient as a map of functions on the group

An identification of the first cohomology with a tangent space that sends the class of the
variation of a family of representations to the derivative of its projection gives, for a Lie
group over any model with corners, a linear map on all functions from the group to the Lie algebra
that is onto on cocycles, kills exactly the coboundaries among them and sends velocities of curves
to derivatives.

## Main results

* `Goldman.exists_periodMap`: that linear map.
-/

open Function LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set (π →* G)}

/-- The adjoint action as a linear endomorphism of the model space. -/
abbrev adL (g : G) : E →L[ℝ] E := LieGroup.adjoint I G g

/-- **The differential of the projection on functions on the group.** -/
theorem exists_periodMap (p : U → M) (φ : U)
    (hΘ : letI := LieGroup.modelChartedSpace I G
      haveI := LieGroup.lieGroup_model I G
      ∃ Θ : H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
          TangentSpace (𝓡 d) (p φ),
        ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (ρ : P → U) (y : P),
          (∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => (ρ q).1 γ) y) → ρ y = φ → ∀ v : P,
          ∃ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
            (∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => (ρ q).1 γ) y v) ∧
            @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, P) (𝓡 d) (fun q => p (ρ q)) y v) =
              @id (EuclideanSpace ℝ (Fin d)) (Θ (H1π _ u))) :
    ∃ T : (π → E) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ w, ∃ u, (∀ g g', u (g * g') =
        u g + adL I (φ.1 g) (u g')) ∧ T u = w) ∧
      (∀ u, (∀ g g', u (g * g') = u g + adL I (φ.1 g) (u g')) →
        (T u = 0 ↔ ∃ X : E, ∀ g, u g = adL I (φ.1 g) X - X)) ∧
      ∀ ρ : ℝ → U, (∀ g, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => (ρ t).1 g) 0) → ρ 0 = φ → ∀ u,
        (∀ g, (velocity I (fun t => (ρ t).1) g : E) = u g) →
          @id (EuclideanSpace ℝ (Fin d))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t => p (ρ t)) 0 (1 : ℝ)) = T u := by
  let := LieGroup.modelChartedSpace I G
  have := LieGroup.lieGroup_model I G
  obtain ⟨Θ, hΘ⟩ := hΘ
  let R := Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)
  have hAd : ∀ (g : π) (X : E),
      @id E (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ.1 g) X) = adL I (φ.1 g) X := fun g X =>
    congrArg (fun L : E →L[ℝ] E => L X)
      (LieGroup.mfderiv_model_model I G (fun h => φ.1 g * h * (φ.1 g)⁻¹) 1)
  let Z : Submodule ℝ (π → E) :=
    { carrier := {u | ∀ g g', u (g * g') = u g + adL I (φ.1 g) (u g')}
      zero_mem' := fun g g' => by simp
      add_mem' := fun {u v} hu hv g g' => by
        simp only [Pi.add_apply, hu g g', hv g g', map_add]
        abel
      smul_mem' := fun r u hu g g' => by simp only [Pi.smul_apply, hu g g', smul_add, map_smul] }
  have hmem : ∀ u : Z, (fun g => @id (GroupLieAlgebra 𝓘(ℝ, E) G) (u.1 g)) ∈ cocycles₁ R :=
    fun u => (mem_cocycles₁_iff (A := R) _).2 fun g g' => by
      refine (u.2 g g').trans ((add_comm _ _).trans ?_)
      exact congrArg (· + u.1 g) (hAd g (u.1 g')).symm
  let toC : Z →ₗ[ℝ] cocycles₁ R :=
    { toFun := fun u => ⟨fun g => @id (GroupLieAlgebra 𝓘(ℝ, E) G) (u.1 g), hmem u⟩
      map_add' := fun u v => rfl
      map_smul' := fun r u => rfl }
  let L : Z →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun u => @id (EuclideanSpace ℝ (Fin d)) (Θ (H1π R (toC u)))
      map_add' := fun u v => by
        simp only [map_add]
        rfl
      map_smul' := fun r u => by
        simp only [map_smul]
        rfl }
  have hback : ∀ c : cocycles₁ R, ∃ u : Z, toC u = c := fun c => by
    refine ⟨⟨fun g => @id E (c g), fun g g' => ?_⟩, rfl⟩
    refine ((mem_cocycles₁_iff (A := R) c).1 c.2 g g').trans ((add_comm _ _).trans ?_)
    exact congrArg (fun z : E => @id E (c g) + z) (hAd g (c g'))
  obtain ⟨T, hT⟩ := LinearMap.exists_extend L
  have hTL : ∀ (u : π → E) (hu : u ∈ Z), T u = L ⟨u, hu⟩ := fun u hu =>
    LinearMap.congr_fun hT ⟨u, hu⟩
  refine ⟨T, fun w => ?_, fun u hu => ?_, fun ρ hρ hρ0 u hvel => ?_⟩
  · obtain ⟨x, hx⟩ := Θ.surjective w
    have hπs : Surjective (H1π R).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨c, rfl⟩ := hπs x
    obtain ⟨u, rfl⟩ := hback c
    exact ⟨u.1, u.2, (hTL u.1 u.2).trans hx⟩
  · rw [hTL u hu]
    show Θ (H1π R (toC ⟨u, hu⟩)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, H1π_eq_zero_iff]
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨@id E X, fun g => ?_⟩
      have h := congrFun hX g
      rw [d₀₁_hom_apply] at h
      exact h.symm.trans (congrArg (fun z : E => z - @id E X) (hAd g X))
    · rintro ⟨X, hX⟩
      refine ⟨@id (GroupLieAlgebra 𝓘(ℝ, E) G) X, funext fun g => ?_⟩
      rw [d₀₁_hom_apply]
      exact (congrArg (fun z : E => z - X) (hAd g X)).trans (hX g).symm
  · have hρ' : ∀ g, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => (ρ t).1 g) 0 := fun g =>
      (LieGroup.contMDiffAt_model_iff I G).2 (hρ g)
    obtain ⟨c, hc, hcd⟩ := hΘ ρ 0 hρ' hρ0 1
    obtain ⟨v, rfl⟩ := hback c
    have huv : u = v.1 := funext fun g => by
      refine (hvel g).symm.trans (Eq.trans ?_ (hc g).symm)
      refine Eq.trans ?_ (velocity_eq_rightLogDeriv (c := fun t => (ρ t).1) g (hρ' g))
      exact (congrArg (fun L : ℝ →L[ℝ] E => L 1)
        (LieGroup.mfderiv_model I G (fun t : ℝ => (ρ t).1 g * ((ρ 0).1 g)⁻¹) (0 : ℝ))).symm
    rw [huv, hTL v.1 v.2]
    exact hcd

end Goldman
