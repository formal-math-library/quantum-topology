import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationInverts
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationZero
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspendedTensors

/-!
# The deformations of a glued point are linear

When the deformations in two charts and their overlap have tensor products as components and
loops on vector spaces, those of the glued point are the maps out of a complex with the duals of
the kernels and cokernels of the restriction maps as its homology.

## Main results

* `LanglandsSpectral.isLocalOverModules_deformationsOver`.
* `LanglandsSpectral.isLinearDeformationFunctor_deformations_of_gluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open SSet (overFibreMap IsLocalAlong)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **Deformations are local over modules** as soon as they take squares to pullbacks. -/
theorem isLocalOverModules_deformationsOver {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = pointVertex K)
    (hpullback : ∀ S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K),
      IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
        (S.map (WithInitial.homTo WalkingCospan.right))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
      (∀ n, Function.Surjective
        ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
      IsLocalAlong (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
          (deformationsOver K Y σ)) :
    IsLocalOverModules (deformationsOver K Y σ) where
  leftFibration := leftFibrations_deformationsOver hσ
  inverts f hf := isLocalAlong_deformationsOver_of_quasiIso hσ f hf
  pullback := hpullback
  zero {V} hV := by
    have := isIso_simplicialAugmentation_app (K := K)
      (M := (Functor.const SimplexCategoryᵒᵖ).obj V) (Functor.isZero _ fun _ => hV)
    exact isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ _

variable {Y X U W : Prestack k} {σ : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  {M₁ M₂ M N₁ N₂ N : ModuleCat.{u} K} {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M} {ρ₁ : N₁ ⟶ N} {ρ₂ : N₂ ⟶ N}

/-- **The deformations of a glued point are linear.** -/
theorem isLinearDeformationFunctor_deformations_of_gluing (h : a ≫ f = c ≫ g)
    (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
    (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σW)
    (hg : g.left.app _ σU = σW) (hσ : Y.proj.app _ σ = pointVertex K) (hK : IsField K)
    (hY : IsLocalOverModules (deformationsOver K Y σ))
    (hX : IsLocalOverModules (deformationsOver K X σX))
    (hU : IsLocalOverModules (deformationsOver K U σU))
    (hW : IsLocalOverModules (deformationsOver K W σW))
    (hconn : ∀ E : SimplicialObject (ModuleCat.{u} K),
      (∀ i < 2, ((normalisedChains K).obj E).ExactAt i) →
        Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) E)))
    (hX₁ : ∀ V, Subsingleton
      (SSet.π₀ (moduleFibre (deformationsOver K X σX) ((suspendedModules K).obj V))))
    (hU₁ : ∀ V, Subsingleton
      (SSet.π₀ (moduleFibre (deformationsOver K U σU) ((suspendedModules K).obj V))))
    {φ₁ : ∀ V : ModuleCat.{u} K, TensorProduct K M₁ V ≃
      SSet.π₀ (objectFibre (deformationsOver K X σX) ((constModules K).obj V))}
    {φ₂ : ∀ V : ModuleCat.{u} K, TensorProduct K M₂ V ≃
      SSet.π₀ (objectFibre (deformationsOver K U σU) ((constModules K).obj V))}
    {φ : ∀ V : ModuleCat.{u} K, TensorProduct K M V ≃
      SSet.π₀ (objectFibre (deformationsOver K W σW) ((constModules K).obj V))}
    (hφ₁ : IsTensorComponents (constModules K) M₁ φ₁)
    (hφ₂ : IsTensorComponents (constModules K) M₂ φ₂)
    (hφ : IsTensorComponents (constModules K) M φ)
    (hσ₁ : IsTensorComponentsMap (deformationsMap f hf) σ₁ φ₁ φ)
    (hσ₂ : IsTensorComponentsMap (deformationsMap g hg) σ₂ φ₂ φ)
    {ψ₁ : LoopComponents (deformationsOver K X σX) (constModules K) N₁}
    {ψ₂ : LoopComponents (deformationsOver K U σU) (constModules K) N₂}
    {ψ : LoopComponents (deformationsOver K W σW) (constModules K) N}
    (hψ₁ : ∀ t, IsTensorComponents (constModules K) N₁ (ψ₁ t))
    (hψ₂ : ∀ t, IsTensorComponents (constModules K) N₂ (ψ₂ t))
    (hψ : ∀ t, IsTensorComponents (constModules K) N (ψ t))
    (hρ₁ : ∀ t t' (e : t ≫ deformationsMap f hf = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap f hf) e) ρ₁ (ψ₁ t) (ψ t'))
    (hρ₂ : ∀ t t' (e : t ≫ deformationsMap g hg = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap g hg) e) ρ₂ (ψ₂ t) (ψ t'))
    (hX₀ : ∀ (t : ModuleSection (deformationsOver K X σX)) (V : ModuleCat.{u} K)
      (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t) ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hU₀ : ∀ (t : ModuleSection (deformationsOver K U σU)) (V : ModuleCat.{u} K)
      (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t) ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hW₀ : ∀ (t : ModuleSection (deformationsOver K W σW)) (V : ModuleCat.{u} K)
      (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t) ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    [Module.Finite K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference σ₁ σ₂))]
    [Module.Finite K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference ρ₁ ρ₂))] :
    IsLinearDeformationFunctor (deformationsOver K Y σ)
      (ModuleCat.of K (Module.Dual K (LinearMap.ker (legsDifference ρ₁ ρ₂))))
      (ModuleCat.of K
        (Module.Dual K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)) ×
          Module.Dual K (LinearMap.ker (legsDifference σ₁ σ₂))))
      (ModuleCat.of K (Module.Dual K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom)))) where
  leftFibration := hY.leftFibration
  inverts := hY.inverts
  pullback := hY.pullback
  connected := hconn
  componentsZero := hasLinearComponents_deformations_const h hlift ha hc hf hg hσ hK hY.pullback
    hφ₁ hφ₂ hσ₁ hσ₂ hψ hρ₁ hρ₂
  componentsOne := hasLinearComponents_deformations_suspended h hlift ha hc hf hg hσ hK hX₁ hU₁
    (ψ₁ := suspendedLoopComponents hX φ₁) (ψ₂ := suspendedLoopComponents hU φ₂)
    (ψ := suspendedLoopComponents hW φ)
    (isTensorComponents_suspendedLoopComponents hW φ hφ)
    (fun t t' e => isTensorComponentsMap_suspendedLoopComponents hX φ₁ hW _ hσ₁ t t' e)
    (fun t t' e => isTensorComponentsMap_suspendedLoopComponents hU φ₂ hW _ hσ₂ t t' e)
  componentsLoops := hasLinearComponents_deformations_loops h hlift ha hc hf hg hσ hK hψ₁ hψ₂
    hρ₁ hρ₂ hW₀
  discreteLoops := isWeakEquivalence_toUnit_deformations_loops h hlift ha hc hf hg hσ hX₀ hU₀ hW₀

end LanglandsSpectral

end
