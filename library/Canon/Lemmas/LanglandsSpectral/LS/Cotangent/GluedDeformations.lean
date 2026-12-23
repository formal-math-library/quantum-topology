import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationGluing
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationZero
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedLinear
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ProductComponents

/-!
# The groups of deformations of a glued point

Let the points of a prestack `Y` be glued from those of `X` and `U` over `V`, and let the
deformations of a point over `K` in each of the three have tensor products as components and as
loops on vector spaces, and only one component on suspended ones for `X` and `U`.  Then the
deformations in `Y` have the maps out of duals of finite-dimensional kernels and cokernels as
components and loops.

## Main results

* `LanglandsSpectral.hasLinearComponents_deformations_const`.
* `LanglandsSpectral.hasLinearComponents_deformations_suspended`.
* `LanglandsSpectral.hasLinearComponents_deformations_loops`.
* `LanglandsSpectral.isWeakEquivalence_toUnit_deformations_loops`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open SSet (overFibreMap IsLocalAlong)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

variable (K) in
/-- The constant simplicial modules. -/
abbrev constModules : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K) :=
  Functor.const SimplexCategoryᵒᵖ

/-- A section of a left fibration over simplicial modules. -/
abbrev ModuleSection (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :
    Type (u + 1) :=
  Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D

/-- Identifications of the loops at every section with a tensor product. -/
abbrev LoopComponents (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
    (T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)) (N : ModuleCat.{u} K) :
    Type (u + 1) :=
  ∀ (t : ModuleSection D) (V : ModuleCat.{u} K),
    TensorProduct K N V ≃ SSet.π₀ (objectFibre (pathFibreProduct t t) (T.obj V))

variable {Y X U W : Prestack k} {σ : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  (h : a ≫ f = c ≫ g)
  (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
  (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσ : Y.proj.app _ σ = pointVertex K)

include h ha hc hf hg in
/-- Sections of the three parts induced by one section have one image. -/
theorem section_comp_deformationsMap (t : ModuleSection (deformationsOver K Y σ)) :
    (t ≫ deformationsMap (K := K) c hc) ≫ deformationsMap g hg =
      (t ≫ deformationsMap a ha) ≫ deformationsMap f hf := by
  rw [Category.assoc, Category.assoc, deformationsMap_square h ha hc hf hg]

variable {M₁ M₂ M N₁ N₂ N : ModuleCat.{u} K} {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M} {ρ₁ : N₁ ⟶ N}
  {ρ₂ : N₂ ⟶ N}

include h hlift ha hc hf hg hσ in
/-- **The components on vector spaces.** -/
theorem hasLinearComponents_deformations_const (hK : IsField K)
    (hpullback : ∀ S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K),
      IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
        (S.map (WithInitial.homTo WalkingCospan.right))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
      (∀ n, Function.Surjective
        ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
      IsLocalAlong (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
          (deformationsOver K Y σ))
    {φ₁ : ∀ V : ModuleCat.{u} K, TensorProduct K M₁ V ≃
      SSet.π₀ (objectFibre (deformationsOver K X σX) ((constModules K).obj V))}
    {φ₂ : ∀ V : ModuleCat.{u} K, TensorProduct K M₂ V ≃
      SSet.π₀ (objectFibre (deformationsOver K U σU) ((constModules K).obj V))}
    {φ : ∀ V : ModuleCat.{u} K, TensorProduct K M V ≃
      SSet.π₀ (objectFibre (deformationsOver K W σW) ((constModules K).obj V))}
    (hφ₁ : IsTensorComponents (constModules K) M₁ φ₁)
    (hφ₂ : IsTensorComponents (constModules K) M₂ φ₂)
    (hσ₁ : IsTensorComponentsMap (deformationsMap f hf) σ₁ φ₁ φ)
    (hσ₂ : IsTensorComponentsMap (deformationsMap g hg) σ₂ φ₂ φ)
    {ψ₁ : LoopComponents (deformationsOver K X σX) (constModules K) N₁}
    {ψ₂ : LoopComponents (deformationsOver K U σU) (constModules K) N₂}
    {ψ : LoopComponents (deformationsOver K W σW) (constModules K) N}
    (hψ : ∀ t, IsTensorComponents (constModules K) N (ψ t))
    (hρ₁ : ∀ t t' (e : t ≫ deformationsMap f hf = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap f hf) e) ρ₁ (ψ₁ t) (ψ t'))
    (hρ₂ : ∀ t t' (e : t ≫ deformationsMap g hg = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap g hg) e) ρ₂ (ψ₂ t) (ψ t'))
    [Module.Finite K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference σ₁ σ₂))] :
    HasLinearComponents (deformationsOver K Y σ) (constModules K) (ModuleCat.of K
      (Module.Dual K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)) ×
        Module.Dual K (LinearMap.ker (legsDifference σ₁ σ₂)))) := by
  have hσX := proj_app_map ha hσ
  have := isIso_simplicialAugmentation_app (K := K) 
    (M := (constModules K).obj (ModuleCat.of K PUnit.{u + 1}))
    (Functor.isZero _ fun _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1}))
  obtain ⟨t⟩ := exists_deformationsSection hσ
  exact hasLinearComponents_of_gluing (deformationsMap_square h ha hc hf hg)
    (fun V => isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ _)
    (leftFibrations_deformationsOver hσ) (leftFibrations_deformationsOver hσX)
    (leftFibrations_deformationsOver (proj_app_map hc hσ))
    (leftFibrations_deformationsOver (proj_app_map hf hσX))
    (s := t) rfl rfl rfl (section_comp_deformationsMap h ha hc hf hg t) hK
    (preservesPairs_componentsFunctor _ hpullback
      (isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ _))
    hφ₁ hφ₂ hσ₁ hσ₂ (hψ _) (hρ₁ _ _ rfl)
    (hρ₂ _ _ (section_comp_deformationsMap h ha hc hf hg t))

include h hlift ha hc hf hg hσ in
/-- **The components on suspended vector spaces.** -/
theorem hasLinearComponents_deformations_suspended (hK : IsField K)
    (hX₀ : ∀ V, Subsingleton 
      (SSet.π₀ (objectFibre (deformationsOver K X σX) ((suspendedModules K).obj V))))
    (hU₀ : ∀ V, Subsingleton 
      (SSet.π₀ (objectFibre (deformationsOver K U σU) ((suspendedModules K).obj V))))
    {ψ₁ : LoopComponents (deformationsOver K X σX) (suspendedModules K) M₁}
    {ψ₂ : LoopComponents (deformationsOver K U σU) (suspendedModules K) M₂}
    {ψ : LoopComponents (deformationsOver K W σW) (suspendedModules K) M}
    (hψ : ∀ t, IsTensorComponents (suspendedModules K) M (ψ t))
    (hσ₁ : ∀ t t' (e : t ≫ deformationsMap f hf = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap f hf) e) σ₁ (ψ₁ t) (ψ t'))
    (hσ₂ : ∀ t t' (e : t ≫ deformationsMap g hg = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap g hg) e) σ₂ (ψ₂ t) (ψ t'))
    [Module.Finite K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom))] :
    HasLinearComponents (deformationsOver K Y σ) (suspendedModules K) (ModuleCat.of K
      (Module.Dual K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom)))) := by
  have hσX := proj_app_map ha hσ
  obtain ⟨t⟩ := exists_deformationsSection hσ
  exact hasLinearComponents_of_connected (deformationsMap_square h ha hc hf hg)
    (fun V => isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ _)
    (leftFibrations_deformationsOver hσ) (leftFibrations_deformationsOver hσX)
    (leftFibrations_deformationsOver (proj_app_map hc hσ))
    (leftFibrations_deformationsOver (proj_app_map hf hσX))
    (s := t) rfl rfl rfl (section_comp_deformationsMap h ha hc hf hg t) hK hX₀ hU₀
    (hψ _) (hσ₁ _ _ rfl) (hσ₂ _ _ (section_comp_deformationsMap h ha hc hf hg t))

include h hlift ha hc hf hg hσ in
/-- **The loops on vector spaces.** -/
theorem hasLinearComponents_deformations_loops (hK : IsField K)
    {ψ₁ : LoopComponents (deformationsOver K X σX) (constModules K) N₁}
    {ψ₂ : LoopComponents (deformationsOver K U σU) (constModules K) N₂}
    {ψ : LoopComponents (deformationsOver K W σW) (constModules K) N}
    (hψ₁ : ∀ t, IsTensorComponents (constModules K) N₁ (ψ₁ t))
    (hψ₂ : ∀ t, IsTensorComponents (constModules K) N₂ (ψ₂ t))
    (hρ₁ : ∀ t t' (e : t ≫ deformationsMap f hf = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap f hf) e) ρ₁ (ψ₁ t) (ψ t'))
    (hρ₂ : ∀ t t' (e : t ≫ deformationsMap g hg = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap g hg) e) ρ₂ (ψ₂ t) (ψ t'))
    (hW₀ : ∀ (t : ModuleSection (deformationsOver K W σW)) (V : ModuleCat.{u} K)
      (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t) ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    [Module.Finite K (LinearMap.ker (legsDifference ρ₁ ρ₂))]
    (s : ModuleSection (deformationsOver K Y σ)) :
    HasLinearComponents (pathFibreProduct s s) (constModules K) (ModuleCat.of K
      (Module.Dual K (LinearMap.ker (legsDifference ρ₁ ρ₂)))) := by
  have hσX := proj_app_map ha hσ
  have hB := leftFibrations_id (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})
  have hD := leftFibrations_deformationsOver hσ
  have hX := leftFibrations_deformationsOver hσX
  have hU := leftFibrations_deformationsOver (proj_app_map hc hσ)
  have hW := leftFibrations_deformationsOver (proj_app_map hf hσX)
  have hg' := section_comp_deformationsMap h ha hc hf hg s
  have : Subsingleton (SSet.π₀ (MonoidalCategoryStruct.tensorUnit SSet.{u + 1})) :=
    have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
  refine hasLinearComponents_of_connected_loops
    (a := loopsMap (deformationsMap a ha) rfl) (c := loopsMap (deformationsMap c hc) rfl)
    (f := loopsMap (deformationsMap f hf) rfl) (g := loopsMap (deformationsMap g hg) hg') ?_
    (fun V => isHomotopyPullback_loops
      (isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ _) hX hU hW s hD
      rfl rfl rfl hg')
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hD)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hX)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hU)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hW)
    hK (hψ₁ _) (hψ₂ _) (hρ₁ _ _ rfl) (hρ₂ _ _ hg')
    (fun V y => ((hW₀ _ V y).bijective_mapπ₀.1).subsingleton)
  rw [loopsMap, loopsMap, loopsMap, loopsMap, ← pathFibreProduct.mapTerms_comp,
    ← pathFibreProduct.mapTerms_comp]
  congr 1
  exact deformationsMap_square h ha hc hf hg

include h hlift ha hc hf hg hσ in
/-- **The loops on vector spaces have contractible loops.** -/
theorem isWeakEquivalence_toUnit_deformations_loops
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
    (s : ModuleSection (deformationsOver K Y σ)) (V : ModuleCat.{u} K)
    (y : Δ[0] ⟶ moduleFibre (pathFibreProduct s s) ((constModules K).obj V)) :
    HigherCat.IsWeakEquivalence
      (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)) := by
  have hσX := proj_app_map ha hσ
  have hB := leftFibrations_id (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})
  have hD := leftFibrations_deformationsOver hσ
  have hX := leftFibrations_deformationsOver hσX
  have hU := leftFibrations_deformationsOver (proj_app_map hc hσ)
  have hW := leftFibrations_deformationsOver (proj_app_map hf hσX)
  exact isWeakEquivalence_toUnit_loops_of_gluing
    (isHomotopyPullback_loops
      (isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ _) hX hU hW s hD
      rfl rfl rfl (section_comp_deformationsMap h ha hc hf hg s))
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hX)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hU)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hW)
    (pathFibreProduct.leftFibrations_hom _ _ hB hB hD)
    y (hX₀ _ V _) (hU₀ _ V _) (hW₀ _ V _)

end LanglandsSpectral

end
