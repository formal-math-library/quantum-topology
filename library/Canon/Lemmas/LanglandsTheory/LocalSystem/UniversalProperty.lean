import Canon.Lemmas.LanglandsTheory.LocalSystem.Exponential

/-!
# The universal property of the universal local system

Pullback of the universal local system gives a bijection of homotopy classes from the maps
`T ⟶ LS` to the families `T ×_S X_dR ⟶ Z`. The statements name `universalLocalSystem` and
`localSystems` only, no uncurrying.

## Main results

* `LanglandsTheory.nonempty_components_localSystems_equiv`
* `LanglandsTheory.exists_universalFamily`
* `LanglandsTheory.joined_of_universalFamily`
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat SSet
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- The pullback of the universal local system along a map to local systems. -/
abbrev universalFamily {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : T ⟶ (localSystems X Z).obj) : familyBase X T ⟶ Z.obj :=
  Over.homMk (V := Over.mk (pullback.snd (localSystems X Z).obj.hom (schemeDeRham X).obj.hom ≫
      (schemeDeRham X).obj.hom))
    (pullback.lift (pullback.fst T.hom (schemeDeRham X).obj.hom ≫ f.left)
      (pullback.snd T.hom (schemeDeRham X).obj.hom)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (schemeDeRham X).obj.hom) (pullback.lift_snd _ _ _))) ≫
    universalLocalSystem X Z

/-- The family of a map is the pullback of the universal local system. -/
theorem universalFamily_eq_uncurry {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : T ⟶ (localSystems X Z).obj) : universalFamily f = mappingFibration.uncurry f :=
  Over.OverMorphism.ext (uncurry_eq_pullback_universalLocalSystem f).symm

/-- Every family over `T ×_S X_dR` is a pullback of the universal local system, up to homotopy. -/
theorem exists_universalFamily (T : Prestack k) (g : familyBase X T.obj ⟶ Z.obj) :
    ∃ f : T.obj ⟶ (localSystems X Z).obj, mapComponent (universalFamily f) = mapComponent g := by
  simpa only [universalFamily_eq_uncurry] using exists_pullback_universalLocalSystem T g

/-- The pullback of the universal local system determines a map up to homotopy. -/
theorem joined_of_universalFamily (T : Prestack k) {f f' : T.obj ⟶ (localSystems X Z).obj}
    (h : mapComponent (universalFamily f) = mapComponent (universalFamily f')) :
    mapComponent f = mapComponent f' :=
  joined_of_pullback_universalLocalSystem T (by simpa only [universalFamily_eq_uncurry] using h)

/-- The homotopy classes of maps into local systems are those of families over `T ×_S X_dR`. -/
theorem nonempty_components_localSystems_equiv (X : Over (Spec (CommRingCat.of k)))
    (Z T : Prestack k) :
    Nonempty (π₀ (overSHom T.obj (localSystems X Z).obj) ≃
      π₀ (overSHom (familyBase X T.obj) Z.obj)) :=
  ⟨Equiv.ofBijective _ (isHomotopyEquivalence_uncurryMap_localSystems X Z T).bijective_mapπ₀⟩

end LanglandsTheory

end
