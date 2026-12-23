import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.CarriesWedge

/-!
# Carrying by wedges along a change of scalars

Two surjections with identified kernels over new scalars, under changes of scalars from two over
the old ones that respect the identifications, carry the extension of a map to the extension of
what it is carried to.

## Main results

* `LanglandsTheory.carriesWedge_of_semilinearMap`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra TensorProduct
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {M₀ M₁ Q₀ Q₁ M₀' M₁' Q₀' Q₁' : Type u} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup Q₀] [Module R Q₀] [AddCommGroup Q₁] [Module R Q₁]
  [AddCommGroup M₀'] [Module R' M₀'] [AddCommGroup M₁'] [Module R' M₁'] [AddCommGroup Q₀']
  [Module R' Q₀'] [AddCommGroup Q₁'] [Module R' Q₁'] [Module.Finite R M₀] [Module.Projective R M₀]
  [Module.Finite R Q₀] [Module.Projective R Q₀] [Module.Finite R' M₀'] [Module.Projective R' M₀']
  [Module.Finite R' M₁'] [Module.Projective R' M₁'] [Module.Finite R' Q₀']
  [Module.Projective R' Q₀'] [Module.Finite R' Q₁'] [Module.Projective R' Q₁'] {n m : ℕ}

/-- **Carrying by wedges is stable under a change of scalars.** -/
theorem carriesWedge_of_semilinearMap {q₀ : M₀ →ₗ[R] Q₀} {q₁ : M₁ →ₗ[R] Q₁}
    (hq₀ : Function.Surjective q₀) (hq₁ : Function.Surjective q₁)
    (h₀ : ∀ p, Module.rankAtStalk (R := R) M₀ p = n + m)
    (h₀'' : ∀ p, Module.rankAtStalk (R := R) Q₀ p = n)
    {q₀' : M₀' →ₗ[R'] Q₀'} {q₁' : M₁' →ₗ[R'] Q₁'}
    (hq₀' : Function.Surjective q₀') (hq₁' : Function.Surjective q₁')
    (k₀ : ∀ p, Module.rankAtStalk (R := R') M₀' p = n + m)
    (k₁ : ∀ p, Module.rankAtStalk (R := R') M₁' p = n + m)
    (k₀'' : ∀ p, Module.rankAtStalk (R := R') Q₀' p = n)
    (k₁'' : ∀ p, Module.rankAtStalk (R := R') Q₁' p = n)
    {g₀ : M₀ →ₛₗ[algebraMap R R'] M₀'} {g₁ : M₁ →ₛₗ[algebraMap R R'] M₁'}
    {f₀ : Q₀ →ₛₗ[algebraMap R R'] Q₀'} {f₁ : Q₁ →ₛₗ[algebraMap R R'] Q₁'}
    (hc₀ : ∀ v, f₀ (q₀ v) = q₀' (g₀ v)) (hc₁ : ∀ v, f₁ (q₁ v) = q₁' (g₁ v))
    (Λ : R' ⊗[R] M₀ →ₗ[R'] M₀') (hΛ : Function.Bijective Λ) (hΛg : ∀ v, Λ (1 ⊗ₜ v) = g₀ v)
    {ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁}
    {ε' : LinearMap.ker q₀' ≃ₗ[R'] LinearMap.ker q₁'}
    (hε : ∀ (w : LinearMap.ker q₀) (w' : LinearMap.ker q₀'),
      (w' : M₀') = g₀ w → (ε' w' : M₁') = g₁ (ε w))
    {φ : ⋀[R]^n Q₀ →ₗ[R] ⋀[R]^n Q₁} {ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁}
    {φ' : ⋀[R']^n Q₀' →ₗ[R'] ⋀[R']^n Q₁'}
    {ψ' : ⋀[R']^(n + m) M₀' →ₗ[R'] ⋀[R']^(n + m) M₁'}
    (hφ : ∀ q, φ' (semilinearMap (algebraMap R R') n f₀ q) =
      semilinearMap (algebraMap R R') n f₁ (φ q))
    (hψ : ∀ q, ψ' (semilinearMap (algebraMap R R') (n + m) g₀ q) =
      semilinearMap (algebraMap R R') (n + m) g₁ (ψ q))
    (hcarries : CarriesWedge q₀ q₁ ε φ ψ) : CarriesWedge q₀' q₁' ε' φ' ψ' := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_carriesWedge_down hq₀' hq₁' ε' k₀ k₁ k₀'' k₁'' φ'
  suffices e : χ = ψ' from e ▸ hχ
  refine pushedMap_ext Λ hΛ hΛg fun z => ?_
  induction (span_wedgeRight hq₀ h₀ h₀'').ge (Submodule.mem_top (x := z)) using
    Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smulₛₗ, ha]
  | mem z hz =>
    obtain ⟨⟨x, w⟩, rfl⟩ := hz
    obtain ⟨y, hy⟩ := exteriorPower.map_surjective (n := n) hq₁ (φ (exteriorPower.map n q₀ x))
    have hw : ∀ i, g₀ (w i : M₀) ∈ LinearMap.ker q₀' := fun i => by
      rw [LinearMap.mem_ker, ← hc₀, LinearMap.mem_ker.1 (w i).2, map_zero]
    have hrel : φ' (exteriorPower.map n q₀' (semilinearMap (algebraMap R R') n g₀ x)) =
        exteriorPower.map n q₁' (semilinearMap (algebraMap R R') n g₁ y) := by
      rw [map_semilinearMap_comm q₀ q₀' g₀ f₀ hc₀, hφ, ← hy,
        ← map_semilinearMap_comm q₁ q₁' g₁ f₁ hc₁]
    rw [hψ, hcarries x y w hy.symm, semilinearMap_wedgeRight, semilinearMap_wedgeRight]
    refine (hχ _ _ (fun i => ⟨g₀ (w i : M₀), hw i⟩) hrel).trans ?_
    exact congrArg (fun v => wedgeRight n v _) (funext fun i => hε (w i) ⟨_, hw i⟩ rfl)

end LanglandsTheory
