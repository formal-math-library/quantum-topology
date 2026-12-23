import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToDeRham
import Canon.Lemmas.LanglandsStatement.RankOne.DisjointUnion

/-!
# Local systems without their connection

Maps of prestacks restrict along a map `S ⟶ S'` of their sources.  For the map `X ⟶ X_dR` of a
scheme this is the map from the local systems on `X` to the bundles on it that forgets the
connection.

## Main definitions and results

* `LanglandsStatement.restrictMaps f Z`: restriction along `f`.
* `LanglandsStatement.forgetConnection X Z`: the bundle of a local system.
* `LanglandsStatement.prodMap_comp_eval`: evaluation of restrictions.
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u}

section

variable [CommRing k] {S S' : Prestack k} (f : S ⟶ S') (Z : Prestack k)

/-- Restriction of maps along a map of their sources. -/
def restrictMaps : maps S' Z ⟶ maps S Z :=
  ObjectProperty.homMk (mappingFibration.precomp f.hom Z.obj)

/-- The values of a restriction are those at the images. -/
theorem prodMap_comp_eval :
    (Prestack.prod.map (𝟙 (maps S' Z)) f).hom ≫ mappingFibration.eval S'.obj Z.obj =
      (Prestack.prod.map (restrictMaps f Z) (𝟙 S)).hom ≫ mappingFibration.eval S.obj Z.obj := by
  rw [Prestack.prod.map, Prestack.prod.map, Category.comp_id, Category.comp_id]
  exact Over.OverMorphism.ext (mappingFibration.lift_comp_evalMap f.hom)

end

variable [Field k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- **The bundle of a local system**: the map from `LS = Maps(X_dR, Z)` to `Maps(X, Z)` that forgets
the connection. -/
def forgetConnection : localSystems X Z ⟶ maps (schemePrestack X).toPrestack Z :=
  restrictMaps (schemePrestack X).toDeRham Z

end LanglandsStatement

end
