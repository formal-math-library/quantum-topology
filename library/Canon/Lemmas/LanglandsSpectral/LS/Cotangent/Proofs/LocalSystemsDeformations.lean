import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.ConnectedDeformations
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.GluedLinearDeformations
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# The deformations of a local system glued from two charts

A local system on a scheme covered by two opens is a pair of local systems on the opens with a
path on their intersection.  When deformations over `T ⊕ N[n]` on the opens are connected for
positive `n` and those over vector spaces have tensor products as components and loops, the
deformations on the whole are linear, with the kernels and cokernels of the restrictions.

## Main results

* `LanglandsSpectral.isWeakEquivalence_overFibreMap_chartGluing`.
* `LanglandsSpectral.isLinearDeformationFunctor_deformations_localSystems`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry AlgebraicGeometry
open InfinityCat.mappingFibration (precomp)
open LanglandsStatement
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (overFibreMap)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {S U₀₁ U₀ U₁ : Over (Spec (CommRingCat.of k))}
  {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} {c : U₀ ⟶ S} {d : U₁ ⟶ S} [IsOpenImmersion c.left]
  [IsOpenImmersion d.left] (hab : IsPullback a b c d)
  (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)

omit [CharZero k] [IsOpenImmersion c.left] [IsOpenImmersion d.left] [Algebra.FiniteType k H] in
include hab in
/-- Restrictions to the intersection through either chart agree. -/
theorem precomp_chartDeRhamMap_comm :
    precomp (chartDeRhamMap c) Z.obj ≫ precomp (chartDeRhamMap a) Z.obj =
      precomp (chartDeRhamMap d) Z.obj ≫ precomp (chartDeRhamMap b) Z.obj := by
  rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp',
    ← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w]

omit [Algebra.FiniteType k H] in
include hcov hη in
/-- **Gluing is a weak equivalence on every fibre.** -/
theorem isWeakEquivalence_overFibreMap_chartGluing (s : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift
      (precomp (chartDeRhamMap c) Z.obj) (precomp (chartDeRhamMap d) Z.obj)
      (precomp_chartDeRhamMap_comm hab)) s) := by
  have := animatedAlgebras.quasicategory k
  have he := isEquivalenceOver_chartGluing hab hcov Z.property
    (restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hη.2.1)
  have hP := pathFibreProduct.leftFibrations_hom (precomp (chartDeRhamMap a) Z.obj)
    (precomp (chartDeRhamMap b) Z.obj) (localSystems U₀ Z).property (localSystems U₁ Z).property
    (localSystems U₀₁ Z).property
  have hS : SSet.leftFibrations (mappingFibration (schemeDeRham S).obj Z.obj).hom :=
    (localSystems S Z).property
  have := hS.innerFibration
  have := hP.innerFibration
  have := InfinityCat.kanComplex_fibre_of_leftFibration hS s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hP s
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1 (he.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

variable [LocallyOfFiniteType S.hom] [IsSeparated S.hom] [LocallyOfFiniteType U₀.hom]
  [IsSeparated U₀.hom] [LocallyOfFiniteType U₁.hom] [IsSeparated U₁.hom]
  [LocallyOfFiniteType U₀₁.hom] [IsSeparated U₀₁.hom] {K : CommAlgCat.{u} k}
  {σ : (localSystems S Z).points _⦋0⦌} {σ₀ : (localSystems U₀ Z).points _⦋0⦌}
  {σ₁ : (localSystems U₁ Z).points _⦋0⦌} {σ₀₁ : (localSystems U₀₁ Z).points _⦋0⦌}
  {M₀ M₁ M N₀ N₁ N : ModuleCat.{u} K} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M} {q₀ : N₀ ⟶ N} {q₁ : N₁ ⟶ N}

include hab hcov hη in
/-- **The deformations of a glued local system are linear.** -/
theorem isLinearDeformationFunctor_deformations_localSystems
    (h₀ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₀ Z).obj n)
    (h₁ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₁ Z).obj n)
    (h₀₁ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₀₁ Z).obj n)
    (hσ₀ : (precomp (chartDeRhamMap c) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap d) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap a) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap b) Z.obj).left.app _ σ₁ = σ₀₁)
    (hσ : (localSystems S Z).proj.app _ σ = pointVertex K) (hK : IsField K)
    (hS : IsLocalOverModules (deformationsOver K (localSystems S Z) σ))
    (hX : IsLocalOverModules (deformationsOver K (localSystems U₀ Z) σ₀))
    (hU : IsLocalOverModules (deformationsOver K (localSystems U₁ Z) σ₁))
    (hW : IsLocalOverModules (deformationsOver K (localSystems U₀₁ Z) σ₀₁))
    {φ₀ : ∀ V : ModuleCat.{u} K, TensorProduct K M₀ V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₀ Z) σ₀) ((constModules K).obj V))}
    {φ₁ : ∀ V : ModuleCat.{u} K, TensorProduct K M₁ V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₁ Z) σ₁) ((constModules K).obj V))}
    {φ : ∀ V : ModuleCat.{u} K, TensorProduct K M V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₀₁ Z) σ₀₁)
        ((constModules K).obj V))}
    (hφ₀ : IsTensorComponents (constModules K) M₀ φ₀)
    (hφ₁ : IsTensorComponents (constModules K) M₁ φ₁)
    (hφ : IsTensorComponents (constModules K) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ)
    {ψ₀ : LoopComponents (deformationsOver K (localSystems U₀ Z) σ₀) (constModules K) N₀}
    {ψ₁ : LoopComponents (deformationsOver K (localSystems U₁ Z) σ₁) (constModules K) N₁}
    {ψ : LoopComponents (deformationsOver K (localSystems U₀₁ Z) σ₀₁) (constModules K) N}
    (hψ₀ : ∀ t, IsTensorComponents (constModules K) N₀ (ψ₀ t))
    (hψ₁ : ∀ t, IsTensorComponents (constModules K) N₁ (ψ₁ t))
    (hψ : ∀ t, IsTensorComponents (constModules K) N (ψ t))
    (hq₀ : ∀ t t' (e : t ≫ deformationsMap _ ha = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap _ ha) e) q₀ (ψ₀ t) (ψ t'))
    (hq₁ : ∀ t t' (e : t ≫ deformationsMap _ hb = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap _ hb) e) q₁ (ψ₁ t) (ψ t'))
    (hd₀ : ∀ (t : ModuleSection (deformationsOver K (localSystems U₀ Z) σ₀))
      (V : ModuleCat.{u} K) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hd₁ : ∀ (t : ModuleSection (deformationsOver K (localSystems U₁ Z) σ₁))
      (V : ModuleCat.{u} K) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    (hd : ∀ (t : ModuleSection (deformationsOver K (localSystems U₀₁ Z) σ₀₁))
      (V : ModuleCat.{u} K) (y : Δ[0] ⟶ moduleFibre (pathFibreProduct t t)
        ((constModules K).obj V)),
      HigherCat.IsWeakEquivalence
        (SemiCartesianMonoidalCategory.toUnit (HigherCat.hoPullback y y)))
    [Module.Finite K (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference r₀ r₁))]
    [Module.Finite K (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom))]
    [Module.Finite K (LinearMap.ker (legsDifference q₀ q₁))] :
    IsLinearDeformationFunctor (deformationsOver K (localSystems S Z) σ)
      (ModuleCat.of K (Module.Dual K (LinearMap.ker (legsDifference q₀ q₁))))
      (ModuleCat.of K
        (Module.Dual K (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) ×
          Module.Dual K (LinearMap.ker (legsDifference r₀ r₁))))
      (ModuleCat.of K (Module.Dual K (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)))) :=
  have hl := fun (U : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType U.hom]
    [IsSeparated U.hom] => isPostnikovLocal_localSystems U hη
  have hσc : (localSystems U₀ Z).proj.app _ σ₀ = pointVertex K := hσ₀ ▸
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Over.w (precomp (chartDeRhamMap c) Z.obj)) _) σ).trans hσ
  have hσd : (localSystems U₁ Z).proj.app _ σ₁ = pointVertex K := hσ₁ ▸
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Over.w (precomp (chartDeRhamMap d) Z.obj)) _) σ).trans hσ
  isLinearDeformationFunctor_deformations_of_gluing (Y := localSystems S Z)
    (X := localSystems U₀ Z) (U := localSystems U₁ Z) (W := localSystems U₀₁ Z)
    (precomp_chartDeRhamMap_comm hab)
    (isWeakEquivalence_overFibreMap_chartGluing hab hcov hη) hσ₀ hσ₁ ha hb hσ hK hS hX hU hW
    (subsingleton_π₀_moduleFibre_deformations (hl S)
      (fun n => injectiveOnShift_localSystems_of_charts hab hcov Z
        (restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hη.2.1) h₀ h₁ h₀₁
        (hl U₀₁) (by omega)) hσ)
    (subsingleton_π₀_deformations_suspendedModules (hl U₀) (fun n => h₀ _ (by omega)) hσc)
    (subsingleton_π₀_deformations_suspendedModules (hl U₁) (fun n => h₁ _ (by omega)) hσd)
    hφ₀ hφ₁ hφ hr₀ hr₁ hψ₀ hψ₁ hψ hq₀ hq₁ hd₀ hd₁ hd

end LanglandsSpectral
