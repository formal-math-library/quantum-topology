/-
Maps between smooth quotients of representations.
-/
import Canon.Lemmas.Goldman.Representation.CurveLift
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# Maps between smooth quotients of representations

A map between two sets of representations of surface groups that carries smooth families to smooth
families and conjugate representations to conjugate ones descends to a smooth map between the
smooth quotients.  Every tangent vector of a smooth quotient is tangent to the image of a smooth
curve of representations.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_contMDiff_quotientMap`
* `FurtherTheorems.GoldmanNaturality.exists_isSmoothCurve_mfderiv_eq`
-/

open Goldman Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u v

namespace FurtherTheorems.GoldmanNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  {U : Set (π →* G)} {p : U → M}

/-- Through every representation runs a smooth family over the tangent space of the quotient, whose
classes have bijective differential. -/
theorem exists_family_bijective_mfderiv (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (φ : U) :
    ∃ ρ : EuclideanSpace ℝ (Fin d) → U, ρ 0 = φ ∧
      (∀ᶠ y in 𝓝 0, ∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) ∧
      ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun z => p (ρ z)) 0 ∧
      Function.Bijective (mfderiv (𝓡 d) (𝓡 d) (fun z => p (ρ z)) 0) := by
  obtain ⟨n, V, ψ, x, hψ, rfl⟩ := hp.exists_parametrization_through φ
  obtain ⟨R, hR, hRsm, hRp, hRd⟩ := hp.exists_total hψ x
  obtain ⟨A₀, hA₀⟩ := LinearMap.exists_rightInverse_of_surjective (projDeriv p ψ x).toLinearMap
    (LinearMap.range_eq_top.2 ((hp.submersion n V ψ hψ).2 x))
  let A := A₀.toContinuousLinearMap
  let τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := fun z => x + A z
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add A.contDiff
  have hτ0 : τ 0 = x := by simp [τ]
  have hcomp : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (fun z => p (R (τ z))) 0 :=
    ContMDiffAt.comp (g := fun w => p (R w)) 0 (hτ0.symm ▸ hRp) hτ.contMDiff.contMDiffAt
  refine ⟨fun z => R (τ z), (congrArg R hτ0).trans (hR x), ?_, hcomp, ?_⟩
  · filter_upwards [(V.isOpen.preimage hτ.continuous).eventually_mem
      (show τ 0 ∈ V by rw [hτ0]; exact x.2)] with z hz γ
    exact ContMDiffAt.comp (g := fun w => (R w).1 γ) z (hRsm γ ⟨τ z, hz⟩) hτ.contMDiff.contMDiffAt
  · have hd : ∀ v : EuclideanSpace ℝ (Fin d),
        @id (EuclideanSpace ℝ (Fin d)) (mfderiv (𝓡 d) (𝓡 d) (fun z => p (R (τ z))) 0 v) = v := by
      intro v
      have h1 : HasMFDerivAt (𝓡 d) (𝓡 n) τ 0 A := (A.hasFDerivAt.const_add _).hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 n) (𝓡 d) (fun w => p (R w)) (τ 0)
          (mfderiv (𝓡 n) (𝓡 d) (fun w => p (R w)) x) := by
        rw [hτ0]
        exact (hRp.mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 := (h2.comp (0 : EuclideanSpace ℝ (Fin d)) h1).mfderiv
      refine (DFunLike.congr_fun h3 v).trans ?_
      refine (DFunLike.congr_fun hRd (A v)).trans ?_
      exact LinearMap.congr_fun hA₀ v
    exact Function.bijective_iff_has_inverse.2 ⟨id, hd, hd⟩

/-- Every tangent vector of a smooth quotient at the class of a representation is tangent to the
image of a smooth curve through the representation. -/
theorem exists_isSmoothCurve_mfderiv_eq (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (φ : U)
    (v : TangentSpace (𝓡 d) (p φ)) :
    ∃ a : ℝ → U, a 0 = φ ∧ IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 ∧
        @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) = v := by
  obtain ⟨ρ, rfl, hρ, hρp, hbij⟩ := exists_family_bijective_mfderiv hp φ
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin d), @id (EuclideanSpace ℝ (Fin d))
      (mfderiv (𝓡 d) (𝓡 d) (fun z => p (ρ z)) 0 w) = v := hbij.2 v
  let τ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => t • w
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.smul contDiff_const
  have hτ0 : τ 0 = 0 := zero_smul ℝ w
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) τ 0 (ContinuousLinearMap.toSpanSingleton ℝ w) :=
    (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 d) (𝓡 d) (fun z => p (ρ z)) (τ 0)
      (mfderiv (𝓡 d) (𝓡 d) (fun z => p (ρ z)) 0) := by
    rw [hτ0]
    exact (hρp.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp (0 : ℝ) h1
  refine ⟨fun t => ρ (τ t), congrArg ρ hτ0, ?_, h3.mdifferentiableAt, ?_⟩
  · exact ⟨_, hτ.continuous.tendsto' 0 0 hτ0 hρ, fun γ t ht => (ContMDiffAt.comp
      (g := fun z => (ρ z).1 γ) t (ht γ) hτ.contMDiff.contMDiffAt).contMDiffWithinAt⟩
  · refine (DFunLike.congr_fun h3.mfderiv (1 : ℝ)).trans (Eq.trans ?_ hw)
    exact congrArg (mfderiv (𝓡 d) (𝓡 d) (fun z => p (ρ z)) 0) (one_smul ℝ w)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {G' : Type v} [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
  {π' : Type} [Group π'] {d' : ℕ} {M' : Type v} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin d')) M'] [IsManifold (𝓡 d') ∞ M'] [T2Space M']
  {U' : Set (π' →* G')} {p' : U' → M'}

/-- A map of representations that carries smooth families to smooth families, and conjugate
representations to conjugate ones, descends to a smooth map of the smooth quotients. -/
theorem exists_contMDiff_quotientMap (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)
    (hp' : IsSmoothQuotient 𝓘(ℝ, E') (𝓡 d') U' p') {g : ℕ} (e : π' ≃* SurfaceGroup g)
    (F : U → U') (hF : ∀ φ ψ, p φ = p ψ → p' (F φ) = p' (F ψ))
    (hFs : ∀ (ρ : EuclideanSpace ℝ (Fin d) → U) (y : EuclideanSpace ℝ (Fin d)),
      (∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun q => (ρ q).1 γ) y) →
        ∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E') ∞ (fun q => (F (ρ q)).1 γ) y) :
    ∃ f : M → M', ContMDiff (𝓡 d) (𝓡 d') ∞ f ∧ ∀ φ, f (p φ) = p' (F φ) := by
  let f : M → M' := fun m => p' (F (hp.surjective m).choose)
  have hf : ∀ φ, f (p φ) = p' (F φ) := fun φ => hF _ _ (hp.surjective (p φ)).choose_spec
  refine ⟨f, fun m => ?_, hf⟩
  obtain ⟨φ, rfl⟩ := hp.surjective m
  obtain ⟨ρ, rfl, hρ, hρp, hbij⟩ := exists_family_bijective_mfderiv hp φ
  obtain ⟨n, V, ψ, x, hψ, hx⟩ := hp'.exists_parametrization_through (F (ρ 0))
  exact Manifold.contMDiffAt_of_comp_eventuallyEq (f := fun z => p (ρ z)) (by simp) hρp hbij
    (hp'.mfderiv_proj_eq e hψ (hFs ρ 0 hρ.self_of_nhds) x hx.symm).1
    (Eventually.of_forall fun z => hf (ρ z))

end FurtherTheorems.GoldmanNaturality
