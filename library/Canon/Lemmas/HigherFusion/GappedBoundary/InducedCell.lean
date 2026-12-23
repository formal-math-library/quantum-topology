/-
The composite of 2-morphisms along an object of the Morita 3-category.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.HigherFusion.GappedBoundary.InducedFunctorKelly
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# Composition of 2-morphisms along an object

A 1-morphism of `Alg₁(Cat_k)` is a bimodule category, and the composite of two of them is their
relative Deligne–Kelly product.  On 2-morphisms this composition is the functor `G ⊠ F` that the
universal property of the product gives.

## Main results

* `HigherFusion.BimodCatC.Composite.existsUnique_isInduced`: the relation
  `HigherFusion.BimodCatC.Composite.IsInduced` defines this functor up to isomorphism.
-/

open CategoryTheory TensorCat

universe w

namespace HigherFusion.BimodCatC.Composite

variable {k : Type w} [Field k] {A B C : TensorCatC k} {M M' : BimodCatC k A B}
  {N N' : BimodCatC k B C} {P P' : BimodCatC k A C}

/-- **The composite of two 2-morphisms along an object.**  Let `P` be the composite of `M` and `N`
and `P'` that of `M'` and `N'`.  For `F : M ⟶ M'` and `G : N ⟶ N'` there is exactly one isomorphism
class of 2-morphisms `H : P ⟶ P'` with isomorphisms `H (n ⊠ m) ≅ G n ⊠ F m` as in `IsInduced`. -/
theorem existsUnique_isInduced (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') : ∃! h : Quotient (isIsomorphicSetoid (P ⟶ P')),
      ∀ H : P ⟶ P', c.IsInduced c' F G H ↔ Quotient.mk _ H = h := by
  have hl := P.leftAction_bilinear.1
  have hr := P.rightAction_bilinear.1
  have hl' := P'.leftAction_bilinear.1
  have hr' := P'.rightAction_bilinear.1
  obtain ⟨H, h⟩ := exists_isInducedFunctor c.isRelativeDeligneKellyProduct c.isBimoduleBalanced
    c'.isBimoduleBalanced hl hr hl' hr' G F
  refine ⟨Quotient.mk _ H, fun H' => ⟨fun h' => Quotient.sound ?_, fun h' => ?_⟩, fun q hq => ?_⟩
  · exact nonempty_iso_of_isInducedFunctor c.isRelativeDeligneKellyProduct hl hr hl' hr' h' h
  · obtain ⟨e⟩ := Quotient.exact h'
    exact IsInducedFunctor.of_iso e.symm h
  · exact ((hq H).1 h).symm

end HigherFusion.BimodCatC.Composite
