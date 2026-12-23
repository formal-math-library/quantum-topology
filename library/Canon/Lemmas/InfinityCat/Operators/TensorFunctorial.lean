import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.Operators.Postcomposition

/-!
# Symmetric monoidal functors commute with tensor products

For a symmetric monoidal functor `f` from `C` to `D` and maps `p` and `q` into `C`, tensoring the
images of `p` and `q` is naturally equivalent to taking the image of their tensor product: both
are the tensor product of the pointwise structures, postcomposition being monoidal.

See more: Lurie, *Higher algebra*, Definition 2.1.3.7.

## Main results

* `InfinityCat.Operators.areNaturallyEquivalent_lift_comp_tensor`: the natural equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- A symmetric monoidal functor commutes with tensor products of maps. -/
theorem areNaturallyEquivalent_lift_comp_tensor {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {K : SSet.{u}}
    {S : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hS : C.IsTensorProduct S)
    {T : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶
      (underlying D.proj : SSet.{u})} (hT : D.IsTensorProduct T)
    (p q : K ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent
      (lift (p ≫ (underlyingFunctor hf).hom) (q ≫ (underlyingFunctor hf).hom) ≫ T)
      ((lift p q ≫ S) ≫ (underlyingFunctor hf).hom) := by
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
    (isOperatorCategory_homotopyIndex (pointwise D K)) (pointwisePost hf K)
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hS p q
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT (p ≫ (underlyingFunctor hf).hom)
    (q ≫ (underlyingFunctor hf).hom)
  exact nonempty_diagramColour_iso_iff.1 ⟨j.symm ≪≫
    (eqToIso (colour_post hf p).symm ⊗ᵢ eqToIso (colour_post hf q).symm) ≪≫
      Functor.Monoidal.μIso Φ (diagramColour p) (diagramColour q) ≪≫ Φ.mapIso i ≪≫
        eqToIso (colour_post hf _)⟩

end Operators

end InfinityCat
