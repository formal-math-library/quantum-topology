import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamily

/-!
# Universal families have invertible adjuncts

A family of classes into parts that is universal, following it being a bijection from the maps
into its object to all families with the degrees of the parts, has an adjunct invertible on
cohomology in degree zero: it differs by an isomorphism from a family that has one.

## Main results

* `LanglandsSatake.adjunct_gradedPre`, `LanglandsSatake.isIso_homology_of_bijOn`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe e'' w' w'' v' v'' u' u''

namespace LanglandsSatake

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C]
  [HasDerivedCategory.{w''} C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {R : DerivedCategory C ⥤ DerivedCategory B}
  (adj : F.mapDerivedCategory ⊣ R) {κ : Type} [Fintype κ] {N : κ → C} {bN : Bicone N}
  (j : κ → ℤ)

/-- The adjunct of a family preceded by a map. -/
theorem adjunct_gradedPre {V Y : B} (f : Y ⟶ V) (z : ∀ n, Abelian.Ext (F.obj V) bN.pt n) :
    adj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        biproduct.lift (familyPart bN j (gradedPre (F.map f) z))) =
      (singleFunctor B 0).map f ≫ adj.homEquiv _ _
        ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
          biproduct.lift (familyPart bN j z)) := by
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  refine biproduct.hom_ext _ _ fun k => ?_
  have hn := (F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc f (familyPart bN j z k)
  simp only [Functor.comp_map] at hn
  simp [familyPart_gradedPre, hn]

/-- **A universal family has an adjunct invertible on `H^0`.** -/
theorem isIso_homology_of_bijOn (hbN : bN.IsBilimit) {V : B}
    (z : ∀ n, Abelian.Ext (F.obj V) bN.pt n) (hz : z ∈ partsClasses bN j (F.obj V))
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE 0] {b : ℤ}
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsLE b]
    (huniv : ∀ Y : B, Set.BijOn (fun f : Y ⟶ V => gradedPre (F.map f) z) Set.univ
      (partsClasses bN j (F.obj Y))) :
    IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
        biproduct.lift (familyPart bN j z)))) := by
  obtain ⟨z₀, hz₀, hiso⟩ := exists_universal_partsClasses F adj hbN j (Iso.refl
    ((homologyFunctor B 0).obj (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧))))
  have h₀ := bijOn_gradedPre_partsClasses (b := b) F adj hbN j z₀ hz₀ hiso
  obtain ⟨g, -, hg⟩ := (h₀ V).surjOn hz
  obtain ⟨h, -, hh⟩ := (huniv _).surjOn hz₀
  dsimp only at hg hh
  have hgh : g ≫ h = 𝟙 V := (huniv V).injOn trivial trivial <| by
    rw [Functor.map_comp, ← gradedPre_gradedPre, hh, hg, F.map_id, gradedPre_id]
  have hhg : h ≫ g = 𝟙 _ := (h₀ _).injOn trivial trivial <| by
    rw [Functor.map_comp, ← gradedPre_gradedPre, hg, hh, F.map_id, gradedPre_id]
  have : IsIso g := ⟨h, hgh, hhg⟩
  rw [← hg, adjunct_gradedPre F adj j g z₀, Functor.map_comp]
  infer_instance

end LanglandsSatake

end
