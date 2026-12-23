/-
Semisimple products of finite tensor categories are products in `Alg₁(Cat_k)`.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneToKelly
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Canon.TensorCat.TC.Product

/-!
# Products of finite semisimple cells in `Alg₁(Cat_k)`

Over a perfect field a semisimple Deligne product of semisimple finite tensor categories, or of
semisimple finite bimodule categories, is a product in `Alg₁(Cat_k)`.

* `HigherFusion.finProductToCatC`, `HigherFusion.finExternalProductToCatC`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k]

/-- A semisimple product of semisimple finite tensor categories, as a product in
`Alg₁(Cat_k)`. -/
def finProductToCatC {C D E : FinTensorCat.{w, w, w + 1} k} [IsSemisimple C.carrier]
    [IsSemisimple D.carrier] [IsSemisimple E.carrier] (T : FinTensorCat.Product C D E) :
    TensorCatC.Product (finToCatC C) (finToCatC D) (finToCatC E) where
  functor := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct :=
    haveI := hasFiniteColimits_of_isFiniteAbelian k E.carrier
    isDeligneKellyProduct_of_isDeligneTensorProduct T.isDeligneTensorProduct

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
  [IsSemisimple A₁.carrier] [IsSemisimple A₂.carrier] [IsSemisimple A.carrier]
  [IsSemisimple B₁.carrier] [IsSemisimple B₂.carrier] [IsSemisimple B.carrier]

/-- A semisimple external product of semisimple finite bimodule categories, as a product in
`Alg₁(Cat_k)`; source and target are exchanged. -/
def finExternalProductToCatC {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
    {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
    {P : FinBimodCat k A B} [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    [IsSemisimple P.carrier] (e : FinBimodCat.ExternalProduct M N TA TB P) :
    BimodCatC.ExternalProduct (finBimodToCatC M) (finBimodToCatC N) (finProductToCatC TB)
      (finProductToCatC TA) (finBimodToCatC P) where
  functor := e.functor
  isDeligneKellyProduct :=
    haveI := hasFiniteColimits_of_isFiniteAbelian k P.carrier
    isDeligneKellyProduct_of_isDeligneTensorProduct e.isDeligneTensorProduct
  leftIso := e.leftIso
  rightIso := e.rightIso
  leftIso_naturality := e.leftIso_naturality
  rightIso_naturality := e.rightIso_naturality
  leftIso_associativity := e.leftIso_associativity
  leftIso_unitality := e.leftIso_unitality
  rightIso_associativity := e.rightIso_associativity
  rightIso_unitality := e.rightIso_unitality
  middle := e.middle

end HigherFusion
