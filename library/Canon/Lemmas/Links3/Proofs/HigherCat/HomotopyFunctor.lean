import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructure
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyFunctor

/-!
# Functors induced on homotopy categories

A map of symmetric monoidal Segal spaces induces a functor of the homotopy categories of the proofs,
`Canon.GammaSpace.homotopyFunctor`. The homotopy categories of the proofs are equivalent to the
official ones, and the equivalences carry this functor to the one that the map induces officially,
`FurtherTheory.IsHomotopyFunctor`.

## Main results

* `Published3.Links.HomotopyFunctor.isHomotopyFunctor_iff`: the functors.
* `Published3.Links.HomotopyFunctor.exists_braided_isMonoidal`: their symmetric monoidal structures.
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge FurtherTheory
open Canon (GammaSpace SimplicialSpace)

namespace Published3.Links.HomotopyFunctor

variable {A B : GammaSpace.{0} 1} (F : A ⟶ B)

/-- A map of diagrams as a map of functors from Segal's category. -/
def gammaMap : ofGammaSpace A ⟶ ofGammaSpace B :=
  Functor.whiskerLeft toCanonGamma (Functor.curry.map F)

variable (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (hB : B.IsSymmetricMonoidalNFoldSegalSpace)

/-- The equivalences of the two homotopy categories commute with the functors of a map. -/
theorem hoCat_map_comp_toOtherHo (m : ℕ) :
    hoCat.map ((gammaMap F).app m) ⋙ toOtherHo hB m =
      toOtherHo hA m ⋙ SimplicialSpace.HomotopyCategory.map
        ((Canon.GammaSpace.segalSpacesMap F).app (Canon.SegalGamma.mk m)) := by
  refine (congrArg (· ⋙ SimplicialSpace.HomotopyCategory.map (toOtherSlice B m))
    (hoCat_map_comp_toSegalHomotopy
    (isSegalSpace_zeroSlice_ofGammaSpace hA m) (isSegalSpace_zeroSlice_ofGammaSpace hB m)
    ((gammaMap F).app m))).trans ?_
  refine (Functor.assoc _ _ _).trans ((congrArg (toSegalHomotopy _ ⋙ ·) ?_).trans
    (Functor.assoc _ _ _).symm)
  refine (SimplicialSpace.HomotopyCategory.map_comp _ _).symm.trans (Eq.trans ?_
    (SimplicialSpace.HomotopyCategory.map_comp _ _))
  exact congrArg (fun F => SimplicialSpace.HomotopyCategory.map F)
    (zeroSliceMap_comp_toFirstDirection ((gammaMap F).app m))

/-- A map of functors from Segal's category to a symmetric monoidal Segal space induces its functor
on homotopy categories, up to isomorphism. -/
theorem isHomotopyFunctor_ofNatTrans_iff
    {A T : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hT : IsSymmetricMonoidal T)
    (f : A ⟶ T) (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))) :
    IsHomotopyFunctor (symmMonoidalFun.ofNatTrans f) G ↔
      Nonempty (G ≅ hoCat.map (f.app (1 : ℕ))) := by
  have hu := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app T
  have e : hoCat.map ((symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans f)).app (1 : ℕ)) =
      hoCat.map (f.app (1 : ℕ)) ⋙ hoCat.map ((symmMonoidalFun.resolutionUnit T).app (1 : ℕ)) := by
    rw [symmMonoidalFun.strictify_ofNatTrans, NatTrans.comp_app, hoCat.map_comp]
  have := isEquivalence_hoCat_map_app hT (isSymmetricMonoidal_resolution hT) _ hu
  constructor
  · rintro ⟨T', w, Z, γ, hT', hw, hZ, -⟩
    obtain ⟨δ⟩ := nonempty_comp_resolutionUnit_iso hT' hw hZ γ
    exact ⟨((Functor.whiskeringRight _ _ _).obj _).preimageIso (δ ≪≫ eqToIso e)⟩
  · rintro ⟨δ⟩
    exact isHomotopyFunctor_of_comp_iso (isSymmetricMonoidal_resolution hT) hu
      (π₀_mk_postcompObj_resolutionUnit _) (Functor.isoWhiskerRight δ _ ≪≫ eqToIso e.symm)

/-- **Functors of homotopy categories.** The official functors that a map of symmetric monoidal
Segal spaces induces on homotopy categories are those that the equivalences of the two homotopy
categories carry to the functor of the proofs. -/
theorem isHomotopyFunctor_iff
    (G : hoCat ((ofGammaSpace A).obj (1 : ℕ)) ⥤ hoCat ((ofGammaSpace B).obj (1 : ℕ))) :
    IsHomotopyFunctor (symmMonoidalFun.ofNatTrans (gammaMap F)) G ↔
      Nonempty (G ⋙ toOtherHo hB 1 ≅ toOtherHo hA 1 ⋙
        (Canon.GammaSpace.homotopyFunctor (hA := hA) (hB := hB) F).toFunctor) := by
  rw [isHomotopyFunctor_ofNatTrans_iff (isSymmetricMonoidal_ofGammaSpace hB)]
  have e := eqToIso (hoCat_map_comp_toOtherHo F hA hB 1)
  exact ⟨fun ⟨δ⟩ => ⟨Functor.isoWhiskerRight δ _ ≪≫ e⟩,
    fun ⟨δ⟩ => ⟨((Functor.whiskeringRight _ _ _).obj (toOtherHo hB 1)).preimageIso (δ ≪≫ e.symm)⟩⟩

/-- The official functor is symmetric monoidal with a structure for which the comparison with the
functor of the proofs is monoidal. -/
theorem exists_braided_isMonoidal
    {G : (hoGammaCategory (isSymmetricMonoidal_ofGammaSpace hA)).Underlying ⥤
      (hoGammaCategory (isSymmetricMonoidal_ofGammaSpace hB)).Underlying}
    (γ : G ⋙ Canon.GammaCategory.underlyingMap (hoDiagramMap hB) ≅
      Canon.GammaCategory.underlyingMap (hoDiagramMap hA) ⋙
        (Canon.GammaSpace.homotopyFunctor (hA := hA) (hB := hB) F).toFunctor) :
    ∃ _ : G.Braided, NatTrans.IsMonoidal γ.hom := by
  have : (Canon.GammaCategory.underlyingMap (hoDiagramMap hB)).IsEquivalence :=
    toOtherHo_isEquivalence hB 1
  let e := (Canon.GammaCategory.underlyingMap (hoDiagramMap hB)).asEquivalence
  let _ : e.functor.Braided :=
    (inferInstance : (Canon.GammaCategory.underlyingMap (hoDiagramMap hB)).Braided)
  let _ : (Canon.GammaSpace.homotopyFunctor (hA := hA) (hB := hB) F).toFunctor.Braided :=
    (inferInstance : (Canon.GammaSpace.homotopyMap (hA := hA) (hB := hB) F).Braided)
  exact exists_braided_isMonoidal_hom e γ

end Published3.Links.HomotopyFunctor
