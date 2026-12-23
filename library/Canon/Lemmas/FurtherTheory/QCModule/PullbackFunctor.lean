import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.FurtherTheory.QCModule.FreeAction

/-!
# Pullback between module categories of sheaves

A commuting square of prestacks gives a functor of module categories of sheaves, from the sheaves on
`U` over those on `V` to the sheaves on `U'` over those on `V'`.

## Main results

* `FurtherTheory.QCModule.exists_sheafModuleMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory.QCModule

variable {k : Type u} [CommRing k] {U U' V V' : Prestack k}

/-- **A commuting square of prestacks gives a map of module categories of sheaves**, which pulls
back the acting sheaves along the one map and those acted on along the other. -/
theorem exists_sheafModuleMap {g : U ⟶ V} {g' : U' ⟶ V'} {v : U' ⟶ U} {w : V' ⟶ V}
    (h : v ≫ g = g' ≫ w) :
    ∃ S : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (pullbackFunctor g) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U')) (pullbackFunctor g'),
      S ≫ leftModuleOfFunctor.toAlgebra _ _ =
          leftModuleOfFunctor.toAlgebra _ _ ≫ pullbackFunctor w ∧
        S ≫ leftModuleOfFunctor.arrow _ _ =
          leftModuleOfFunctor.arrow _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (pullbackFunctor v) :=
  exists_moduleMap (QCPullback.isMonoidalFunctor_lift v _) ((qcMonoidalPullback_comp v g).symm.trans
    ((congrArg qcMonoidalPullback h).trans (qcMonoidalPullback_comp g' w)))

end FurtherTheory.QCModule
