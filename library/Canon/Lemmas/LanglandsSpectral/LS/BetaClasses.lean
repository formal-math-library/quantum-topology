import Canon.Lemmas.LanglandsSpectral.LS.BetaPairing
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# Classes of deformations from components

Let the deformations of a point over `K ⊕ Kᵐ[1]` go to the components of its deformations over
suspended vector spaces, up to isomorphism and naturally in `Kᵐ`, and let these components be
tensor products with a module `Q`.  Then the deformations have classes in `Q ⊗ Kᵐ`.

## Main results

* `LanglandsSpectral.isShiftClass_componentClasses`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack TensorProduct

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {Q : ModuleCat.{u} K}

/-- **Components of the form `Q ⊗ V` give classes of deformations.** -/
theorem isShiftClass_componentClasses
    (hD : SSet.leftFibrations (deformationsOver K Y σ).hom)
    {e : ∀ V : ModuleCat.{u} K, Q ⊗[K] V ≃
      π₀ (objectFibre (deformationsOver K Y σ) ((suspendedModules K).obj V))}
    (he : IsTensorComponents (suspendedModules K) Q e)
    {br : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ →
      π₀ (objectFibre (deformationsOver K Y σ)
        ((suspendedModules K).obj (ModuleCat.of K (Fin m → K))))}
    (hrel : ∀ {m : ℕ} {d d' : ShiftDeformation K (Fin m → K) σ}, d.Rel d' → br m d = br m d')
    (hpush : ∀ {m n : ℕ} (ψ : (Fin m → K) →ₗ[K] (Fin n → K))
      {d : ShiftDeformation K (Fin m → K) σ} {d' : ShiftDeformation K (Fin n → K) σ},
      d'.IsPushforward (x := resolvedDGPoint d.point) d.map
        (resolutionProj _ ≫ coefficientMap ψ) →
      (componentsFunctor hD).map ((suspendedModules K).map (ModuleCat.ofHom ψ)) (br m d) = br n d')
    (hsurj : Function.Surjective (br 1))
    (hinj : ∀ {d d' : ShiftDeformation K (Fin 1 → K) σ}, br 1 d = br 1 d' → d.Rel d') :
    IsShiftClass (Q := Q) fun m d => (e (ModuleCat.of K (Fin m → K))).symm (br m d) where
  apply_eq_of_rel h := congrArg _ (hrel h)
  apply_pushforward {m n} ψ {d d'} h := by
    refine (e (ModuleCat.of K (Fin n → K))).symm_apply_eq.2 ((hpush ψ h).symm.trans ?_)
    exact (congrArg ((componentsFunctor hD).map ((suspendedModules K).map (ModuleCat.ofHom ψ)))
      ((e _).apply_symm_apply (br m d)).symm).trans (he.map_apply hD (ModuleCat.ofHom ψ) _)
  surjective := (e _).symm.surjective.comp hsurj
  rel_of_apply_eq h := hinj ((e _).symm.injective h)

end LanglandsSpectral

end
