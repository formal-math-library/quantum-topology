/-
Pairs of an algebra and a module are fibred over their algebras.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift

/-!
# Modules over animated algebras form an isofibration

Animated algebras with a connective module form an infinity-category, and the projection to the
algebra is an isofibration: a module over an algebra carries along every equivalence of algebras.
So the modules over an algebra, the strict fibre of the projection, are its homotopy fibre.

## Main results

* `InfinityCat.IsIsofibration.of_comp_mono`: the first of two maps whose composite is an
  isofibration, when the second is a monomorphism.
* `DerivedGeometry.isIsofibration_toAlgebra`: the projection to the algebra is an isofibration.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial SSet

/-- When a composite with a monomorphism of quasicategories is an isofibration, so is the first
map. -/
theorem InfinityCat.IsIsofibration.of_comp_mono {X Y Z : SSet.{u}} {r : X ⟶ Y} {i : Y ⟶ Z} [Mono i]
    [Quasicategory Y] (hr : InfinityCat.IsIsofibration (r ≫ i)) :
    InfinityCat.IsIsofibration r := by
  obtain ⟨hX, -, hi, hlift⟩ := hr
  refine ⟨hX, inferInstance, innerFibration_of_comp_mono _ i, fun x y f ⟨I⟩ => ?_⟩
  obtain ⟨z, e, he, hf⟩ := hlift x (i.app _ y) (f.map i) ⟨I.map i⟩
  exact ⟨z, e, he, (mono_iff_injective (i.app _)).1 inferInstance hf⟩

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k : Type u) [CommRing k]

/-- The projection of pairs to their algebras is an isofibration. -/
theorem isIsofibration_toAlgebra :
    InfinityCat.IsIsofibration (animatedModules.toAlgebra k) := by
  have := Cotangent.mono_opIndexMap_zeroModule k
  have := Cotangent.quasicategory_animatedAlgebras k
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ _).ι)
  refine .of_comp_mono (i := animatedAlgebras.ι k) ?_
  rw [Cotangent.toAlgebra_ι]
  exact (InfinityCat.isIsofibration_pre _).comp_fullSubcomplex_ι fun e he h =>
    have ⟨I⟩ := he.nonempty_invStruct
    isProductPreservingModule_of_invertible e I h

end DerivedGeometry
