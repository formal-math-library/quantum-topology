import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# Products of smooth schemes

## Main results

* `LanglandsSatake.smooth_prod`: a product of two smooth schemes over a field is smooth.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

/-- A product of two smooth schemes over a field is smooth. -/
theorem smooth_prod {k : Type u} [Field k] (U V : Over (Spec (CommRingCat.of k))) [hU : Smooth U.hom]
    [hV : Smooth V.hom] : Smooth (U ⨯ V).hom := by
  have := isMultiplicative_smooth.{u}
  have h := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  exact ObjectProperty.prop_prod (MorphismProperty.overObj @Smooth.{u}) _ _ hU hV

end LanglandsSatake
