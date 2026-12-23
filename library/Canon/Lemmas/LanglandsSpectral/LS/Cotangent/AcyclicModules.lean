import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedModules
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ModuleLocality
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Deformations over acyclic simplicial modules

A left fibration local over modules has weakly equivalent fibres at the ends of a
quasi-isomorphism, so
weakly contractible fibres at acyclic simplicial modules, such as the paths of a complex.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_iff_of_isLocalAlong`,
  `LanglandsSpectral.quasiIso_zero_pathModules`.
* `LanglandsSpectral.IsLocalOverModules.isWeakEquivalence_toUnit_iff_of_quasiIso`.
* `LanglandsSpectral.IsLocalOverModules.isWeakEquivalence_toUnit_pathModules`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.mapOver DerivedGeometry
open scoped ZeroObject

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The normalised chains of the simplicial module of a complex are exact where it is. -/
theorem exactAt_normalisedChains_inverse {C : ChainComplex (ModuleCat.{u} K) ℕ}
    (hC : ∀ n, C.ExactAt n) (i : ℤ) :
    ((normalisedChains K).obj ((CategoryTheory.Abelian.DoldKan.equivalence
      (A := ModuleCat.{u} K)).inverse.obj C)).ExactAt i := by
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have h : ∀ n, ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).obj
      (e.inverse.obj C)).ExactAt n := fun n => (hC n).of_iso (e.counitIso.app C).symm
  by_cases hi : ∃ n, natDegrees.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact (HomologicalComplex.extend_exactAt_iff _ natDegrees hn).2 (h n)
  · exact HomologicalComplex.extend_exactAt _ natDegrees i fun n hn => hi ⟨n, hn⟩

variable {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- A left fibration has weakly contractible fibres at both or neither of the ends of a map
along which it is local. -/
theorem isWeakEquivalence_toUnit_iff_of_isLocalAlong (hD : leftFibrations D.hom)
    {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hloc : IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) D) :
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre D M)) ↔
      HigherCat.IsWeakEquivalence (toUnit (moduleFibre D M')) := by
  let p := SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  have := fun {A : SSet.{u + 1}}
    (g : A ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) => hD.kanComplex_mapOver g
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hloc
  have h₀ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).1
  have h₁ := (yonedaEquiv_symm_edge_app (nerve.edgeMk f)).2
  have he₀ := isWeakEquivalence_evalTo (p := p) hD h₀ (InfinityCat.leftAnodyne_vertexZero 1)
  have hpre : ∀ (q : Δ[0] ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
      (hq : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ p = q),
      HigherCat.IsWeakEquivalence (mapOver.precomp _ hq D.hom) := fun q hq => by
    subst hq
    exact hloc
  have he₁ : HigherCat.IsWeakEquivalence (evalTo D.hom (p := p) h₁) :=
    (hpre _ (const_comp_eq h₁)).comp (HigherCat.isWeakEquivalence_of_isIso _)
  exact (HigherCat.isWeakEquivalence_toUnit_iff he₀).symm.trans
    (HigherCat.isWeakEquivalence_toUnit_iff he₁)

/-- The map from zero to the paths of a complex is a quasi-isomorphism. -/
theorem quasiIso_zero_pathModules (E : ChainComplex (ModuleCat.{u} K) ℤ) :
    QuasiIso ((normalisedChains K).map
      (0 : (Functor.const SimplexCategoryᵒᵖ).obj (0 : ModuleCat.{u} K) ⟶
        (pathModules K).obj E)) := by
  have hZ : IsZero ((Functor.const SimplexCategoryᵒᵖ).obj (0 : ModuleCat.{u} K)) :=
    Functor.isZero _ fun _ => isZero_zero _
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_exactAt _ i]
  · exact exactAt_normalisedChains_inverse (exactAt_deloopPathObj E) i
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact Functor.map_isZero (HomologicalComplex.homologyFunctor _ _ i)
      (Functor.map_isZero (natDegrees.extendFunctor _) (Functor.map_isZero
        (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).functor hZ))

variable (h : IsLocalOverModules D)
include h

/-- Contractibility of the fibres is invariant under quasi-isomorphisms. -/
theorem IsLocalOverModules.isWeakEquivalence_toUnit_iff_of_quasiIso
    {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : QuasiIso ((normalisedChains K).map f)) :
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre D M)) ↔
      HigherCat.IsWeakEquivalence (toUnit (moduleFibre D M')) :=
  isWeakEquivalence_toUnit_iff_of_isLocalAlong h.leftFibration f (h.inverts f hf)

/-- **The fibres over paths are weakly contractible.** -/
theorem IsLocalOverModules.isWeakEquivalence_toUnit_pathModules
    (E : ChainComplex (ModuleCat.{u} K) ℤ) :
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre D ((pathModules K).obj E))) :=
  (h.isWeakEquivalence_toUnit_iff_of_quasiIso _ (quasiIso_zero_pathModules E)).1
    (h.zero (isZero_zero _))

end LanglandsSpectral

end
