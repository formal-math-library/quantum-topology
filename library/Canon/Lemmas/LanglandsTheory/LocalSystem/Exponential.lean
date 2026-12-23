import Canon.InfinityCat.MappingFibration
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.ComponentsProduct

/-!
# Local systems are the exponential of prestacks

Maps from a prestack `T` to `localSystems X Z` are, up to homotopy over the animated algebras, the
maps from `T ×_S X_dR` to `Z`: the bijection sends `f` to the pullback of the universal local
system along `f`.  On the scheme `Spec k` local systems have the values of `Z` itself, and the map
of local systems of a map of values composes local systems with it.

## Main results

* `LanglandsTheory.isHomotopyEquivalence_uncurryMap_localSystems`
* `LanglandsTheory.exists_pullback_universalLocalSystem`
* `LanglandsTheory.joined_of_pullback_universalLocalSystem`
* `LanglandsTheory.exists_constantLocalSystem`
* `LanglandsTheory.localSystemsMap_universalLocalSystem`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry
  InfinityCat SSet LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- The product of a prestack with `X_dR` over the animated algebras, the source of its families
of local systems. -/
abbrev familyBase (T : Over (animatedAlgebras k : SSet.{u + 1})) :
    Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (pullback.snd T.hom (schemeDeRham X).obj.hom ≫ (schemeDeRham X).obj.hom)

/-- The component of a map over the animated algebras in the space of maps. -/
abbrev mapComponent {A B : Over (animatedAlgebras k : SSet.{u + 1})} (f : A ⟶ B) :
    π₀ (overSHom A B) :=
  π₀.mk ((overSHomEquiv A B f).app _ PUnit.unit)

/-- **The universal property of local systems**: composition with the universal local system is a
homotopy equivalence from the maps of `T` to local systems to the maps of `T ×_S X_dR` to `Z`. -/
theorem isHomotopyEquivalence_uncurryMap_localSystems (T : Prestack k) :
    IsHomotopyEquivalence
      (mappingFibration.uncurryMap T.obj (schemeDeRham X).obj Z.obj) :=
  mappingFibration.isHomotopyEquivalence_uncurryMap T.property Z.property

variable {X Z}

/-- The family of local systems of a map is the pullback of the universal local system. -/
theorem uncurry_eq_pullback_universalLocalSystem {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : T ⟶ (localSystems X Z).obj) :
    (mappingFibration.uncurry f).left =
      pullback.lift (pullback.fst T.hom (schemeDeRham X).obj.hom ≫ f.left)
        (pullback.snd T.hom (schemeDeRham X).obj.hom)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)) ≫
        (universalLocalSystem X Z).left :=
  rfl

/-- The universal local system is the family of the identity of local systems. -/
theorem uncurry_id_eq_universalLocalSystem :
    mappingFibration.uncurry (𝟙 (localSystems X Z).obj) = universalLocalSystem X Z := by
  refine Over.OverMorphism.ext ?_
  refine (uncurry_eq_pullback_universalLocalSystem _).trans ?_
  refine (congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)).trans
    (Category.id_comp _)
  · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm

/-- On maps over the base, composition with evaluation on spaces of maps is `uncurry`. -/
theorem uncurryMap_app_overSHomEquiv {S : SSet.{u}} {T N W : Over S}
    (f : T ⟶ mappingFibration N W) :
    (mappingFibration.uncurryMap T N W).app (op ⦋0⦌)
        ((overSHomEquiv T (mappingFibration N W) f).app (op ⦋0⦌) PUnit.unit) =
      (overSHomEquiv _ W (mappingFibration.uncurry f)).app (op ⦋0⦌) PUnit.unit := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun g =>
    ConcreteCategory.hom_ext _ _ fun p => congrArg ((mappingFibration.evalMap N W).app n) ?_))
  refine (congrArg SSet.yonedaEquiv ?_).trans
    ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm p) _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _)))
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((congrArg (SSet.yonedaEquiv.symm p ≫ ·)
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((congrArg (SSet.yonedaEquiv.symm p ≫ ·)
      (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Currying sends the component of a map to that of its family. -/
theorem mapπ₀_uncurryMap_mapComponent (T : Over (animatedAlgebras k : SSet.{u + 1}))
    (f : T ⟶ (localSystems X Z).obj) :
    mapπ₀ (mappingFibration.uncurryMap T (schemeDeRham X).obj Z.obj) (mapComponent f) =
      mapComponent (mappingFibration.uncurry f) :=
  congrArg π₀.mk (uncurryMap_app_overSHomEquiv f)

/-- **Every family of local systems is pulled back from the universal one**, up to homotopy. -/
theorem exists_pullback_universalLocalSystem (T : Prestack k)
    (g : familyBase X T.obj ⟶ Z.obj) :
    ∃ f : T.obj ⟶ (localSystems X Z).obj,
      mapComponent (mappingFibration.uncurry f) = mapComponent g := by
  obtain ⟨c, hc⟩ := (isHomotopyEquivalence_uncurryMap_localSystems X Z T).bijective_mapπ₀.2
    (mapComponent g)
  induction c using π₀.rec with
  | mk v =>
    let f := (overSHomEquiv T.obj (localSystems X Z).obj).symm
      ((SSet.unitHomEquiv _).symm v)
    refine ⟨f, (mapπ₀_uncurryMap_mapComponent _ f).symm.trans ?_⟩
    have hv : mapComponent f = π₀.mk v := congrArg π₀.mk
      ((congrArg (fun a => a.app (op ⦋0⦌) PUnit.unit)
          ((overSHomEquiv T.obj (localSystems X Z).obj).apply_symm_apply
            ((SSet.unitHomEquiv _).symm v))).trans ((SSet.unitHomEquiv _).apply_symm_apply v))
    exact (congrArg (mapπ₀ _) hv).trans hc

/-- **A map to local systems is determined by the pullback of the universal local system**, up to
homotopy. -/
theorem joined_of_pullback_universalLocalSystem (T : Prestack k)
    {f f' : T.obj ⟶ (localSystems X Z).obj}
    (h : mapComponent (mappingFibration.uncurry f) = mapComponent (mappingFibration.uncurry f')) :
    mapComponent f = mapComponent f' :=
  (isHomotopyEquivalence_uncurryMap_localSystems X Z T).bijective_mapπ₀.1
    ((mapπ₀_uncurryMap_mapComponent _ f).trans (h.trans (mapπ₀_uncurryMap_mapComponent _ f').symm))

/-- A point of `Z`, such as the trivial torsor of `Z = pt/G`, gives the constant local system on
`X`: the universal local system pulls back along it to the constant family. -/
theorem exists_constantLocalSystem (π : Prestack.point k ⟶ Z) :
    ∃ f : (Prestack.point k).obj ⟶ (localSystems X Z).obj,
      mapComponent (mappingFibration.uncurry f) =
        mapComponent ((Over.homMk (pullback.fst (Prestack.point k).obj.hom (schemeDeRham X).obj.hom)
          pullback.condition : familyBase X (Prestack.point k).obj ⟶ (Prestack.point k).obj) ≫
            π.hom) :=
  exists_pullback_universalLocalSystem _ _

/-- The family of a map takes at a pair of a point of `T` and a point of `X_dR` the value of the
map at the point of `T`, evaluated at the point of `X_dR`. -/
theorem uncurry_app {S : SSet.{u}} {T N W : Over S} (f : T ⟶ mappingFibration N W)
    {n : SimplexCategoryᵒᵖ} (p : (pullback T.hom N.hom).obj n) :
    ∃ h, (mappingFibration.uncurry f).left.app n p =
      mappingFibration.evalSimplex (f.left.app n ((pullback.fst T.hom N.hom).app n p))
        (SSet.yonedaEquiv.symm ((pullback.snd T.hom N.hom).app n p)) h := by
  let l : pullback T.hom N.hom ⟶ pullback (mappingFibration N W).hom N.hom :=
    pullback.lift (pullback.fst T.hom N.hom ≫ f.left) (pullback.snd T.hom N.hom)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition))
  have hl₁ : l ≫ pullback.fst _ _ = pullback.fst T.hom N.hom ≫ f.left := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd _ _ = pullback.snd T.hom N.hom := pullback.lift_snd _ _ _
  let q := l.app n p
  have h₁ : mappingFibration.pairLeft q = f.left.app n ((pullback.fst T.hom N.hom).app n p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ n) p
  have h₂ : mappingFibration.pairRight q =
      SSet.yonedaEquiv.symm ((pullback.snd T.hom N.hom).app n p) :=
    congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ n) p)
  exact ⟨h₁ ▸ h₂ ▸ mappingFibration.pairRight_hom q, (mappingFibration.evalSimplex_congr h₁ h₂ (h := mappingFibration.pairRight_hom q))⟩

/-- The value of a simplex followed by a map is the image of its value. -/
theorem evalSimplex_postcomp {S : SSet.{u}} {N W W' : Over S} (g : W ⟶ W')
    {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n) (z : SSet.stdSimplex.obj n.unop ⟶ N.left)
    (hz : z ≫ N.hom = x.base) :
    mappingFibration.evalSimplex (W := W') ((mappingFibration.postcomp N g).left.app n x) z hz =
      g.left.app n (mappingFibration.evalSimplex x z hz) := by
  refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_comp _ _)
  change _ ≫ constantTriple N x.base ≫ x.map.left ≫ g.left = _
  simp only [Category.assoc]
  rfl

section Field

variable {l : Type u} [Field l] {Y : Over (Spec (CommRingCat.of l))}

/-- The map of local systems of a map of values `g` composes families with `g`. -/
theorem localSystemsMap_universalLocalSystem {W W' : Prestack l} (g : W ⟶ W')
    {T : Over (animatedAlgebras l : SSet.{u + 1})} (f : T ⟶ (localSystems Y W).obj) :
    mappingFibration.uncurry (f ≫ (localSystemsMap Y g).hom) =
      mappingFibration.uncurry f ≫ g.hom := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun p => ?_))
  obtain ⟨h₁, e₁⟩ := uncurry_app (f ≫ (localSystemsMap Y g).hom) p
  obtain ⟨h₂, e₂⟩ := uncurry_app f p
  exact e₁.trans ((evalSimplex_postcomp g.hom _ _ h₂).trans
    (congrArg (g.hom.left.app n) e₂.symm))

end Field

end LanglandsTheory

end
