import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.StratumSheaves
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SupportedIsos
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidUnique

/-!
# Exact sequences of sections with support

Let a family of maps of complexes be exact on the maps from the shifts of the sheaves on a locally
closed substack. Then it is exact on the cohomology of the sections with support there.

## Main results

* `FurtherNotions.WebsterWilliamson.isExactFamily_comp_restriction`: exactness in terms of sections.
* `FurtherNotions.WebsterWilliamson.isExactFamily_of_stratumSheaves`: exactness in terms of maps from
  sheaves on a locally closed substack.
-/

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}

/-- A family of maps is exact on the cohomology over an open substack, if every section that they
kill comes locally from one of the objects. -/
theorem isExactFamily_comp_restriction {C : Type*} [Category* C] {Λ : Type} {X : Λ → C}
    {f : ∀ I J, X I ⟶ X J} (H : C ⥤ Charts.WeilSheaf S F R)
    (h : ∀ J, ∃ I, ∀ (p : Chart S F) (x : (H.obj (X J)).obj.obj (op p)), p.point ∈ V.1 p.ring →
      (∀ L, (H.map (f J L)).hom.app (op p) x = 0) → ∀ T : PrimeSpectrum p.ring,
        ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
          T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
            ∃ y, (H.map (f I J)).hom.app (op q) y = (H.obj (X J)).obj.map g.op x) :
    IsExactFamily (H ⋙ Charts.restriction F R V) f := fun J T x hx ↦ by
  obtain ⟨I, h⟩ := h J
  have := (Charts.extensionByZeroAdjunction F R V).rightAdjoint_preservesLimits
  have := (Charts.restrictionAdjunction F R V).leftAdjoint_preservesColimits
  let π := cokernel.π (H.map (f I J))
  have hE := (ShortComplex.exact_cokernel (H.map (f I J))).map (Charts.restriction F R V)
  obtain ⟨T', e, he, y, hy⟩ := (ShortComplex.exact_iff_exact_up_to_refinements _).1 hE x <| by
    ext ⟨p, hp⟩ t
    refine eq_zero_of_vanishesAt (G := cokernel (H.map (f I J))) fun P ↦ ?_
    obtain ⟨q, g, hg, hP, y, hy⟩ := h p (x.hom.app (op ⟨p, hp⟩) t) hp
      (fun L ↦ ConcreteCategory.congr_hom (congr(($(hx L)).hom.app (op ⟨p, hp⟩))) t) P
    refine ⟨q, g, hg, hP, (NatTrans.naturality_apply π.hom g.op _).symm.trans
      ((congrArg (π.hom.app (op q)) hy.symm).trans ?_)⟩
    exact ConcreteCategory.congr_hom
      (congr(($(cokernel.condition (H.map (f I J)))).hom.app (op q))) y
  exact ⟨T', e, he, I, y, hy⟩

/-- Finitely many maps from the free sheaf of a chart vanish near every point, if they do in the
cohomology. -/
theorem exists_isEtale_forall_comp_eq_zero {p : Chart S F} {n : ℤ} {ι : Type*} (I : Finset ι)
    {K : ι → Plus (Charts.WeilSheaf S F R)}
    (f : ∀ i, (Plus.singleFunctor _ n).obj (freeSheaf R p) ⟶ K i)
    (h : ∀ i ∈ I, toHomology (f i) = 0) (T : PrimeSpectrum p.ring) :
    ∃ (q : Chart S F) (g : q ⟶ p), Chart.IsEtale g ∧
      T ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∀ i ∈ I, (Plus.singleFunctor _ n).map (freeYonedaMap g) ≫ f i = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, by simp⟩
  | insert i I hi ih =>
    obtain ⟨q, g, hg, ⟨Q, rfl⟩, hq⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    let a := (Plus.singleFunctor _ n).map (freeYonedaMap g) ≫ f i
    have ha : toHomology a = 0 := by
      rw [toHomology_singleFunctor_map_comp, h i (Finset.mem_insert_self i I), comp_zero]
    obtain ⟨r, g', hg', ⟨Q', rfl⟩, hr⟩ := (vanishesAt_toHomology_iff a Q).1 (by
      rw [ha, map_zero]
      exact ⟨q, 𝟙 q, .id, ⟨Q, rfl⟩, map_zero _⟩)
    refine ⟨r, g' ≫ g, hg'.comp hg, ⟨Q', rfl⟩, fun j hj ↦ ?_⟩
    rw [freeYonedaMap_comp, Functor.map_comp, Category.assoc]
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact hr
    · rw [hq j hj, comp_zero]

/-- The maps from the restriction of a sheaf to the complement of `U` to the sections with support
there. -/
theorem bijective_comp_of_isOpenQuotient {M N : Charts.WeilSheaf S F R} {s : M ⟶ N}
    (hs : IsOpenQuotient (Charts.openSubstack_of_hom F U) s) (n : ℤ)
    (K : Plus (Charts.WeilSheaf S F R)) : Function.Bijective
      fun f : ((Plus.singleFunctor _ 0).obj N)⟦n⟧ ⟶ (Charts.closedPart F R U true).obj K ↦
        ((Plus.singleFunctor _ 0).map s)⟦n⟧' ≫ f := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  have hT := isLocalisation_directImage (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  have hF := isLocalisation_extension (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  obtain ⟨e, he⟩ := exists_closedPart_shift_iso hs n
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
    ((hF.bijective_app_comp (C := Charts.closedPart F R U false)
      (isZero_extension_true_iff_false.1 (hT.2.2 K)) _).comp e.homFromEquiv.symm.bijective)
  exact (congrArg (· ≫ f) he.symm).trans (Category.assoc _ _ _)

/-- The maps from a sheaf on the complement of `U` to the sections with support there. -/
theorem bijective_comp_fromSupport {M : Charts.WeilSheaf S F R}
    (hM : IsZero ((Charts.restriction F R U).obj M)) (n : ℤ) (K : Plus (Charts.WeilSheaf S F R)) :
    Function.Bijective
      fun f : ((Plus.singleFunctor _ 0).obj M)⟦n⟧ ⟶ (Charts.closedPart F R U true).obj K ↦
        f ≫ (fromSupport F R U).app K := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U true
  exact (isLocalisation_directImage (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)).bijective_comp_app (A := Charts.closedPart F R U true)
      (((shiftFunctor _ n).map_isZero (isZero_extension_true_single hM)).of_iso
        (((Charts.extension F R U true).commShiftIso n).app _)) K

/-- A family of maps is exact on the cohomology of the sections with support in a closed substack,
over an open one, if it is exact on the maps from the shifts of the sheaves on the intersection. -/
theorem isExactFamily_of_stratumSheaves {Λ : Type} [Fintype Λ]
    {X : Λ → Plus (Charts.WeilSheaf S F R)} {f : ∀ I J, X I ⟶ X J}
    (h : ∀ J, ∃ I, ∀ (M : Charts.WeilSheaf S F R), stratumSheaves F R U V M → ∀ (n : ℤ)
      (x : ((Plus.singleFunctor _ 0).obj M)⟦n⟧ ⟶ X J), (∀ L, x ≫ f J L = 0) →
        ∃ y, x = y ≫ f I J) (j : ℤ) : IsExactFamily (closedCohomology F R U V true j) f := by
  refine isExactFamily_comp_restriction (Charts.closedPart F R U true ⋙ Plus.homologyFunctor _ j)
    fun J ↦ ?_
  obtain ⟨I, h⟩ := h J
  refine ⟨I, fun p x hp hx T ↦ ?_⟩
  obtain ⟨q, g, hg, ⟨Q, rfl⟩, a, ha⟩ := exists_toHomology_eq x T
  let A := Charts.closedPart F R U true
  have h₀ (L) : toHomology (a ≫ A.map (f J L)) = 0 := sectionEquiv.injective <| by
    rw [toHomology_comp, sectionEquiv_comp, ha, map_zero]
    refine (NatTrans.naturality_apply ((Plus.homologyFunctor _ j).map (A.map (f J L))).hom g.op
      x).trans ((congrArg _ (hx L)).trans (map_zero _))
  obtain ⟨r, g', hg', ⟨Q', rfl⟩, hr⟩ := exists_isEtale_forall_comp_eq_zero .univ
    (fun L ↦ a ≫ A.map (f J L)) (fun L _ ↦ h₀ L) Q
  let a' := (Plus.singleFunctor _ j).map (freeYonedaMap g') ≫ a
  obtain ⟨M, s, hs⟩ := exists_isOpenQuotient (hP := Charts.openSubstack_of_hom F U) (freeSheaf R r)
  have hM : stratumSheaves F R U V M := stratumSheaves_of_isOpenQuotient
    (Charts.openSubstack_of_hom F V (g' ≫ g) hp) hs
  let σ := ((Plus.singleFunctors (Charts.WeilSheaf S F R)).shiftIso (-j) j 0 (by lia)).app
    (freeSheaf R r)
  have hφ := bijective_comp_of_isOpenQuotient hs (-j)
  have hι := bijective_comp_fromSupport hM.1 (-j)
  obtain ⟨b, hb⟩ := (hφ _).2 (σ.hom ≫ a')
  have hb₀ (L) : b ≫ A.map (f J L) = 0 := (hφ _).1 <| by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (σ.hom ≫ ·) ((Category.assoc _ _ _).trans
      (hr L (Finset.mem_univ L)))).trans ?_)
    exact comp_zero.trans comp_zero.symm
  have hA {I J} := (fromSupport F R U).naturality (f I J)
  obtain ⟨y, hy⟩ := h M hM (-j) (b ≫ (fromSupport F R U).app (X J)) fun L ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (hA (J := L)).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hb₀ L)).trans zero_comp)
  obtain ⟨y', rfl⟩ := (hι _).2 y
  have hy' : y' ≫ A.map (f I J) = b := (hι _).1 <| by
    refine (Category.assoc _ _ _).trans ((congrArg (y' ≫ ·) (hA (I := I) (J := J))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans hy.symm
  refine ⟨r, g' ≫ g, hg'.comp hg, ⟨Q', rfl⟩, sectionEquiv (toHomology (σ.inv ≫
    ((Plus.singleFunctor _ 0).map s)⟦-j⟧' ≫ y')), ?_⟩
  have ha' : (σ.inv ≫ ((Plus.singleFunctor _ 0).map s)⟦-j⟧' ≫ y') ≫ A.map (f I J) = a' := by
    rw [Category.assoc, Category.assoc, hy']
    exact (σ.inv_comp_eq).2 hb
  refine (sectionEquiv_comp _ _).symm.trans ((congrArg sectionEquiv
    ((toHomology_comp _ _).symm.trans (congrArg toHomology ha'))).trans ?_)
  rw [toHomology_singleFunctor_map_comp, sectionEquiv_freeYonedaMap_comp, ha, op_comp,
    Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

end FurtherNotions.WebsterWilliamson
