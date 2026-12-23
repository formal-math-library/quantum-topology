/-
The zigzags of a semisimple tensor category and its monoidal opposite in `Alg₁(Cat_k)`.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Chains
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Product
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularModule
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ProductSwap

/-!
# The zigzags of a semisimple tensor category in `Alg₁(Cat_k)`

The evaluation and coevaluation of Douglas, Schommer-Pries and Snyder run in the opposite
direction to those of `Alg₁(Cat_k)`: with the factors of the products exchanged, the coevaluation
becomes the evaluation, and the evaluation the coevaluation. For a semisimple `C` they satisfy
the two zigzag equivalences.

* `HigherFusion.exists_zigzag_finToCatC`, `HigherFusion.exists_zigzag'_finToCatC`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k)
  [IsSemisimple C.carrier] [IsSemisimple C.mop.carrier]
  {E E' : FinTensorCat.{w, w, w + 1} k} [IsSemisimple E.carrier] [IsSemisimple E'.carrier]
  (P : FinTensorCat.Product C C.mop E) (P' : FinTensorCat.Product C.mop C E')

/-- The zigzag on `C`. -/
theorem exists_zigzag_finToCatC :
    ∃ (W : TensorCatC k) (T : TensorCatC.Product (finToCatC C) (finToCatC E) W)
      (T' : TensorCatC.Product (finToCatC E') (finToCatC C) W)
      (U : TensorCatC.Product (finToCatC C) (TensorCatC.vect k) (finToCatC C))
      (U' : TensorCatC.Product (TensorCatC.vect k) (finToCatC C) (finToCatC C))
      (I : BimodCatC k (finToCatC C) W) (J : BimodCatC k W (finToCatC C))
      (Z : BimodCatC k (finToCatC C) (finToCatC C)),
    TensorCatC.Product.IsAssociative (finProductToCatC P'.swap) (finProductToCatC P.swap) T T' ∧
      U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (BimodCatC.ExternalProduct (BimodCatC.regular (finToCatC C))
          (finBimodToCatC P.evaluation) U T I) ∧
          Nonempty (BimodCatC.ExternalProduct (finBimodToCatC P'.coevaluation)
            (BimodCatC.regular (finToCatC C)) T' U' J) ∧
            Nonempty (BimodCatC.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatC.regular (finToCatC C))) := by
  have hV : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨W, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C E'
  have hW : IsSemisimple W.carrier := T.isSemisimple
  obtain ⟨T', hT⟩ := FinTensorCat.Product.exists_isAssociative P P' T
  obtain ⟨U, hU⟩ := C.exists_product_isRightUnit
  obtain ⟨U', hU'⟩ := C.exists_product_isLeftUnit
  obtain ⟨I, ⟨eI⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C) P'.coevaluation U T
  obtain ⟨J, ⟨eJ⟩⟩ :=
    FinBimodCat.exists_externalProduct P.evaluation (FinBimodCat.regular C) T' U'
  obtain ⟨hZ⟩ := FinTensorCat.nonempty_composite_zigzag hT hU hU' eI eJ
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  have hcoev : IsSemisimple P'.coevaluation.carrier := ‹IsSemisimple C.carrier›
  have hr : IsSemisimple (FinBimodCat.regular C).carrier := ‹IsSemisimple C.carrier›
  have hI : IsSemisimple I.carrier := eI.isDeligneTensorProduct.isSemisimple
  have hJ : IsSemisimple J.carrier := eJ.isDeligneTensorProduct.isSemisimple
  exact ⟨finToCatC W, finProductToCatC T'.swap, finProductToCatC T.swap,
    finProductToCatC U'.swap, finProductToCatC U.swap, finBimodToCatC J, finBimodToCatC I,
    BimodCatC.regular (finToCatC C), hT.swap, hU'.swap, hU.swap,
    ⟨finExternalProductToCatC eJ.swap⟩, ⟨finExternalProductToCatC eI.swap⟩,
    ⟨finCompositeToCatC hZ⟩, ⟨Bicategory.Equivalence.id _⟩⟩

/-- The zigzag on the monoidal opposite of `C`. -/
theorem exists_zigzag'_finToCatC :
    ∃ (W : TensorCatC k) (T : TensorCatC.Product (finToCatC C.mop) (finToCatC E') W)
      (T' : TensorCatC.Product (finToCatC E) (finToCatC C.mop) W)
      (U : TensorCatC.Product (finToCatC C.mop) (TensorCatC.vect k) (finToCatC C.mop))
      (U' : TensorCatC.Product (TensorCatC.vect k) (finToCatC C.mop) (finToCatC C.mop))
      (I : BimodCatC k (finToCatC C.mop) W) (J : BimodCatC k W (finToCatC C.mop))
      (Z : BimodCatC k (finToCatC C.mop) (finToCatC C.mop)),
    TensorCatC.Product.IsAssociative (finProductToCatC P.swap) (finProductToCatC P'.swap) T T' ∧
      U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (BimodCatC.ExternalProduct (finBimodToCatC P.evaluation)
          (BimodCatC.regular (finToCatC C.mop)) U' T' I) ∧
          Nonempty (BimodCatC.ExternalProduct (BimodCatC.regular (finToCatC C.mop))
            (finBimodToCatC P'.coevaluation) T U J) ∧
            Nonempty (BimodCatC.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatC.regular (finToCatC C.mop))) := by
  have hV : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  obtain ⟨W₂, ⟨S⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop E
  have hW₂ : IsSemisimple W₂.carrier := S.isSemisimple
  obtain ⟨S', hS⟩ := FinTensorCat.Product.exists_isAssociative P' P S
  obtain ⟨V, hV₁⟩ := C.mop.exists_product_isRightUnit
  obtain ⟨V', hV₁'⟩ := C.mop.exists_product_isLeftUnit
  obtain ⟨I₂, ⟨eI₂⟩⟩ :=
    FinBimodCat.exists_externalProduct P'.coevaluation (FinBimodCat.regular C.mop) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular C.mop) P.evaluation S V
  obtain ⟨hZ₂⟩ := FinTensorCat.nonempty_composite_zigzagMirror hS hV₁ hV₁' eI₂ eJ₂
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  have hcoev : IsSemisimple P'.coevaluation.carrier := ‹IsSemisimple C.carrier›
  have hr : IsSemisimple (FinBimodCat.regular C.mop).carrier := ‹IsSemisimple C.mop.carrier›
  have hI₂ : IsSemisimple I₂.carrier := eI₂.isDeligneTensorProduct.isSemisimple
  have hJ₂ : IsSemisimple J₂.carrier := eJ₂.isDeligneTensorProduct.isSemisimple
  exact ⟨finToCatC W₂, finProductToCatC S'.swap, finProductToCatC S.swap,
    finProductToCatC V'.swap, finProductToCatC V.swap, finBimodToCatC J₂,
    finBimodToCatC I₂, BimodCatC.regular (finToCatC C.mop), hS.swap, hV₁'.swap, hV₁.swap,
    ⟨finExternalProductToCatC eJ₂.swap⟩, ⟨finExternalProductToCatC eI₂.swap⟩,
    ⟨finCompositeToCatC hZ₂⟩, ⟨Bicategory.Equivalence.id _⟩⟩

end HigherFusion
