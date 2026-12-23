/-
Tensor categories as algebra objects for the Deligne–Kelly product.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Tensor categories are algebra objects of `Cat_k`

An algebra object of `Cat_k` has a multiplication `A ⊠ A ⥤ A`, a right exact linear functor on the
Deligne–Kelly product.  By the universal property of the product this is the same as a tensor
product that is right exact and linear in each variable.

* `HigherFusion.TensorCatC.exists_multiplication`: the multiplication of a tensor category, unique
  up to a unique isomorphism.
* `HigherFusion.isRightExactBilinear_curriedTensor_iff`: a monoidal structure has a multiplication
  exactly if its tensor product is right exact and linear in each variable.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace HigherFusion

/-- A monoidal structure on a finitely cocomplete linear category comes from a right exact linear
functor on the Deligne–Kelly product `C ⊠ C` exactly if the tensor product is right exact and
linear in each variable. -/
theorem isRightExactBilinear_curriedTensor_iff {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteColimits C] {P : Type u}
    [Category.{v} P] [Preadditive P] [Linear k P] {T : C ⥤ C ⥤ P}
    (hT : IsDeligneKellyProduct k T) :
    IsRightExactBilinear k (curriedTensor C) ↔ ∃ m : P ⥤ C, IsRightExactLinear k m ∧
      Nonempty (T ⋙ (Functor.whiskeringRight C P C).obj m ≅ curriedTensor C) := by
  refine ⟨exists_factorization_of_isDeligneKellyProduct hT _, fun ⟨m, hm, ⟨e⟩⟩ => ⟨fun X => ?_,
    fun X => ?_⟩⟩
  · exact IsRightExactLinear.of_iso (e.app X) (rexFunctors_comp k C (hT.rexBifunctor.1 X) hm)
  · exact IsRightExactLinear.of_iso (((flipFunctor C C C).mapIso e).app X)
      (rexFunctors_comp k C (hT.rexBifunctor.2 X) hm)

/-- **A tensor category is an algebra object of `Cat_k`**: its tensor product is a right exact
linear functor `m : A ⊠ A ⥤ A` on the Deligne–Kelly product, and two such functors are isomorphic by
exactly one isomorphism that respects the tensor products. -/
theorem TensorCatC.exists_multiplication {k : Type w} [Field k] (A : TensorCatC k)
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    {T : A.carrier ⥤ A.carrier ⥤ P} (hT : IsDeligneKellyProduct k T) :
    (∃ m : P ⥤ A.carrier, IsRightExactLinear k m ∧
      Nonempty (T ⋙ (Functor.whiskeringRight A.carrier P A.carrier).obj m ≅
        curriedTensor A.carrier)) ∧
    ∀ m m' : P ⥤ A.carrier, IsRightExactLinear k m → IsRightExactLinear k m' →
      ∀ (e : T ⋙ (Functor.whiskeringRight A.carrier P A.carrier).obj m ≅ curriedTensor A.carrier)
        (e' : T ⋙ (Functor.whiskeringRight A.carrier P A.carrier).obj m' ≅
          curriedTensor A.carrier),
        ∃! θ : m ≅ m', ∀ a b, θ.hom.app ((T.obj a).obj b) ≫ (e'.hom.app a).app b =
          (e.hom.app a).app b := by
  refine ⟨(isRightExactBilinear_curriedTensor_iff hT).1 A.tensor_bilinear,
    fun m m' hm hm' e e' => ?_⟩
  refine (existsUnique_congr fun θ => ?_).1
    (exists_natIso_of_isDeligneKellyProduct hT hm hm' (e ≪≫ e'.symm))
  exact forall₂_congr fun a b => Iso.eq_comp_inv ((e'.app a).app b)

end HigherFusion
