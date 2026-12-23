import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Cycles
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SingleMaps

/-!
# Sections of the cohomology as maps from free sheaves

A map from the free sheaf of a chart, in the degree `n`, to a complex of sheaves gives a section of
the cohomology of the complex. Near each point every section comes from such a map, and the section
vanishes near a point if and only if the map does.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_toHomology_eq`
* `FurtherNotions.WebsterWilliamson.vanishesAt_toHomology_iff`
-/

open CategoryTheory Limits DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {K : Plus (Charts.WeilSheaf S F R)} {n : ℤ}
  {p q : Chart S F}

/-- Near every point, an epimorphism to the free sheaf of a chart has a section. -/
theorem exists_isEtale_comp_eq {X : Charts.WeilSheaf S F R}
    (e : X ⟶ Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)) [Epi e]
    (T : PrimeSpectrum p.ring) : ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
      T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ s : Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of R R) ⟶ X,
          s ≫ e = freeYonedaMap g := by
  obtain ⟨q, g, hg, hT, t, ht⟩ := exists_isEtale_app_eq e (sectionEquiv (𝟙 _)) T
  refine ⟨q, g, hg, hT, sectionEquiv.symm t, sectionEquiv.injective ?_⟩
  rw [sectionEquiv_comp, AddEquiv.apply_symm_apply, ht, ← sectionEquiv_freeYonedaMap_comp,
    Category.comp_id]

/-- Near every point, a section of the cohomology comes from a map of the free sheaf of a chart. -/
theorem exists_toHomology_eq (t : ((Plus.homologyFunctor _ n).obj K).obj.obj (op p))
    (T : PrimeSpectrum p.ring) : ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
      T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ f : (Plus.singleFunctor _ n).obj
            (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of R R)) ⟶ K,
          sectionEquiv (toHomology f) = ((Plus.homologyFunctor _ n).obj K).obj.map g.op t := by
  obtain ⟨X, e, f, he, h⟩ := exists_epi_toHomology_eq (sectionEquiv.symm t)
  obtain ⟨q, g, hg, hT, s, hs⟩ := exists_isEtale_comp_eq e T
  refine ⟨q, g, hg, hT, (Plus.singleFunctor _ n).map s ≫ f, ?_⟩
  rw [toHomology_singleFunctor_map_comp, h, reassoc_of% hs,
    sectionEquiv_freeYonedaMap_comp, AddEquiv.apply_symm_apply]

theorem freeYonedaMap_comp {r : Chart S F} (g' : r ⟶ q) (g : q ⟶ p) :
    freeYonedaMap (J := etaleTopology S F) (R := R) (g' ≫ g) =
      freeYonedaMap g' ≫ freeYonedaMap g := by
  have h {p q : Chart S F} (g : q ⟶ p) := sectionEquiv_freeYonedaMap_comp g
    (𝟙 (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)))
  simp only [Category.comp_id] at h
  refine sectionEquiv.injective ?_
  rw [sectionEquiv_freeYonedaMap_comp, h, h, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- The section that a map from the free sheaf of a chart gives vanishes near a point if and only if
the map vanishes there. -/
theorem vanishesAt_toHomology_iff (f : (Plus.singleFunctor _ n).obj
      (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)) ⟶ K) (T : PrimeSpectrum p.ring) :
    VanishesAt ((Plus.homologyFunctor _ n).obj K) (sectionEquiv (toHomology f)) T ↔
      ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
        T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
          (Plus.singleFunctor _ n).map (freeYonedaMap g) ≫ f = 0 := by
  have key {q : Chart S F} (g : q ⟶ p) : ((Plus.homologyFunctor _ n).obj K).obj.map g.op
      (sectionEquiv (toHomology f)) =
        sectionEquiv (toHomology ((Plus.singleFunctor _ n).map (freeYonedaMap g) ≫ f)) := by
    rw [toHomology_singleFunctor_map_comp, sectionEquiv_freeYonedaMap_comp]
  constructor
  · rintro ⟨q, g, hg, ⟨Q, rfl⟩, h⟩
    obtain ⟨X, e, he, h⟩ := exists_epi_map_comp_eq_zero (sectionEquiv.injective
      (((key g).symm.trans h).trans (map_zero _).symm))
    obtain ⟨r, g', hg', ⟨Q', rfl⟩, s, hs⟩ := exists_isEtale_comp_eq e Q
    refine ⟨r, g' ≫ g, hg'.comp hg, ⟨Q', rfl⟩, ?_⟩
    rw [freeYonedaMap_comp, ← hs, Category.assoc, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, h, comp_zero]
  · rintro ⟨q, g, hg, hT, h⟩
    refine ⟨q, g, hg, hT, (key g).trans ?_⟩
    rw [h, toHomology_zero, map_zero]

end FurtherNotions.WebsterWilliamson
