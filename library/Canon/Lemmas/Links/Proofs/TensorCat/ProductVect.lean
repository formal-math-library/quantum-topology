/-
The two presentations of a finite tensor category as the product `C ⊠ Vect`.
-/
import Canon.Lemmas.Links.Proofs.TensorCat.VectProduct

/-!
# A finite tensor category as its Deligne tensor product with vector spaces on the right

The functor `Published.TensorCategory.productVect k C` exhibits a tensor category `C` as `C ⊠ Vect`.
It sends the pair of an object `X` and a vector space `V` to `V ⊙ X`, a direct sum of copies of `X`,
one for each vector of a basis of `V`. The presentation `TensorCat.FinTensorCat.rightUnitProduct C`
sends the same pair to `T (X, V)`, where `T` is a chosen tensoring of `C` by vector spaces. The two
monoidal functors are isomorphic.

* `Published.Links.ProductVect.presentation`: the first functor presents `C` as `C ⊠ Vect`.
* `Published.Links.ProductVect.exists_iso`: the two monoidal functors are isomorphic.

The isomorphism `V ⊙ X ≅ T (X, V)` is the one that compares the presentations of `C` as `Vect ⊠ C`
(`Published.Links.VectProduct.comparison`).
-/

noncomputable section

namespace Published.Links.ProductVect

open CategoryTheory TensorCat

open Published.TensorCategory VectProduct

attribute [local instance] VectProduct.hasFiniteBiproducts

universe w

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The isomorphism between the two functors from `C × Vect` to `C`. -/
def iso : (productVect k C.carrier).toFunctor ≅ C.rightUnitProduct.functor :=
  NatIso.ofComponents
    (fun x => comparison (C.vectTensoring.obj x.1) (C.vectTensoringUnit x.1) x.2) fun {x y} f =>
      ((VectProduct.iso C).hom.naturality (X := (x.2, x.1)) (Y := (y.2, y.1)) (f.2, f.1)).trans
        (congrArg _ (NatTrans.naturality _ _))

/-- The presentation of a finite tensor category `C` as `C ⊠ Vect` by the monoidal functor
`Published.TensorCategory.productVect`. -/
def presentation : FinTensorCat.Product C (FinTensorCat.vect k) C where
  functor := (productVect k C.carrier).toFunctor
  monoidal := (productVect k C.carrier).core.toMonoidal
  isDeligneTensorProduct := (VectProduct.presentation C).isDeligneTensorProduct.flip

/-- The monoidal functor `Published.TensorCategory.productVect`, which presents a finite tensor
category `C` as `C ⊠ Vect`, agrees with the one of `TensorCat.FinTensorCat.rightUnitProduct`: there
is an isomorphism between them that is compatible with their monoidal structures. -/
theorem exists_iso :
    ∃ e : (presentation C).functor ≅ C.rightUnitProduct.functor, NatTrans.IsMonoidal e.hom :=
  ⟨iso C, unit_comparison C, fun x y => tensor_comparison C x.2 y.2 x.1 y.1⟩

end Published.Links.ProductVect
