import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOverLinear

/-!
# A symmetric fusion category as a fusion category over itself

A braided fusion category `C` over a symmetric category `E` is a fusion category over `E`, by
`CategoryTheory.BraidedCategoryOver.toFusionCategoryOverSymmetric`: the functor from `E` to `C` is
followed by the embedding of `C` in its Drinfeld centre that gives an object the reversed braiding.
A symmetric fusion category `E` is a braided category over itself by the identity functor, and in
this case the construction gives `CategoryTheory.FusionCatOver.self`.

## Main results

* `Published.Links.SelfOver.self_T`: the two central functors are equal.
* `Published.Links.SelfOver.self_eq`: the two fusion categories over `E` are equal.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published.Links.SelfOver

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] (E : Type u) [Category.{v} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E]
  [IsFusionCategory k E] [SymmetricCategory E]

/-- A symmetric fusion category is a braided category over itself, by the identity functor. -/
def braidedSelf : BraidedCategoryOver k E E where
  toFunctor := 𝟭 E
  obj_mem_mugerCenter := SymmetricCategory.symmetry

/-- The functor from `E` to its Drinfeld centre in `CategoryTheory.FusionCatOver.self`, with its
braided structure, is the one that
`CategoryTheory.BraidedCategoryOver.toFusionCategoryOverSymmetric` makes of the identity functor. -/
theorem self_T : (FusionCatOver.self k E).T =
    (braidedSelf k E).toFusionCategoryOverSymmetric.toCentralFunctor := by
  let _ : BraidedCategory (Center E) := reverseBraiding (Center E)
  refine congrArg (CentralFunctor.mk (Center.ofReverseBraided E)) ?_
  apply Functor.Braided.toMonoidal_injective
  ext
  exacts [(Category.comp_id _).symm, (Category.comp_id _).symm, (Category.id_comp _).symm,
    (Category.id_comp _).symm]

/-- The functor from `E` to its Drinfeld centre is full. -/
instance : (braidedSelf k E).toFusionCategoryOverSymmetric.toFunctor.Full :=
  (FusionCatOver.self k E).full

/-- The functor from `E` to its Drinfeld centre is faithful. -/
instance : (braidedSelf k E).toFusionCategoryOverSymmetric.toFunctor.Faithful :=
  (FusionCatOver.self k E).faithful

/-- The symmetric fusion category `E` as a fusion category over itself,
`CategoryTheory.FusionCatOver.self`, is the fusion category `E` with the central functor that
`CategoryTheory.BraidedCategoryOver.toFusionCategoryOverSymmetric` makes of the identity functor. -/
theorem self_eq : FusionCatOver.self k E = FusionCatOver.ofOverSymmetric (FusionCat.mk E)
    (braidedSelf k E).toFusionCategoryOverSymmetric := by
  unfold FusionCatOver.self FusionCatOver.ofOverSymmetric
  congr 1
  exact self_T k E

end Published.Links.SelfOver
