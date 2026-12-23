/-
A duality in `Alg₁(Cat_k)` whose evaluation and coevaluation lie in chains of adjunctions without
being 2-dualizable.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CoevaluationNotTwoDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.FullDualizability
import Canon.Lemmas.TensorCat.Dual.TwoDualizableAssembly
import Canon.Lemmas.TensorCat.Equivalence.Basic

/-!
# Chains of adjunctions for semisimple tensor categories in `Alg₁(Cat_k)`

A semisimple finite tensor category over a perfect field, separable or not, has a dual in
`Alg₁(Cat_k)` with an evaluation and a coevaluation in infinite chains of adjunctions of
1-morphisms. For the vector spaces graded by the group of order two over the field with two
elements the coevaluation is not 2-dualizable, so no units and counits of chains through it lie
in chains again: the category has all duals and adjoints of 1-morphisms and this duality is no
full dualizability.

* `HigherFusion.exists_duality_adjunctionChains`.
* `HigherFusion.exists_duality_adjunctionChains_not_isTwoDualizable`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k]

/-- A semisimple finite tensor category is dual to its monoidal opposite by an evaluation and a
coevaluation in chains of adjunctions. The coevaluation is the evaluation of the 3-category of
finite tensor categories, so it is not 2-dualizable if that is not, for any product with the
monoidal opposite. -/
theorem exists_duality_adjunctionChains (C : FinTensorCat.{w, w, w + 1} k)
    [IsSemisimple C.carrier] [IsSemisimple C.mop.carrier]
    (h : ∀ (E : FinTensorCat.{w, w, w + 1} k) (P : FinTensorCat.Product C C.mop E),
      IsSemisimple E.carrier →
        ¬ (finBimodToCatC P.evaluation).IsTwoDualizable) :
    ∃ d : TensorCatC.Duality (finToCatC C) (finToCatC C.mop),
      Nonempty (BimodCatC.AdjunctionChain d.ev) ∧ Nonempty (BimodCatC.AdjunctionChain d.coev) ∧
        ¬ d.coev.IsTwoDualizable := by
  obtain ⟨E, E', P, P', co, ⟨Ψ⟩, ⟨c⟩, ⟨c'⟩⟩ :=
    FinTensorCat.exists_adjunctionChain_evaluation_coevaluation C
  have hV : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have hE : IsSemisimple E.carrier := P.isSemisimple
  have hE' : IsSemisimple E'.carrier := P'.isSemisimple
  have hev : IsSemisimple P.evaluation.carrier := ‹IsSemisimple C.carrier›
  have hco' : IsSemisimple P'.coevaluation.carrier := ‹IsSemisimple C.carrier›
  have hco : IsSemisimple co.carrier := by
    have := FinBimodCat.isEquivalence_of_equivalence Ψ
    exact IsSemisimple.of_isEquivalence Ψ.hom.toFunctor.asEquivalence.inverse
  obtain ⟨⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨hZ⟩, ⟨eZ⟩⟩,
    ⟨W₂, S, S', V, V', I₂, J₂, Z₂, hS, hV₁, hV₁', ⟨eI₂⟩, ⟨eJ₂⟩, ⟨hZ₂⟩, ⟨eZ₂⟩⟩⟩ :=
      FinTensorCat.exists_zigzag_of_equivalence_coevaluation P P' Ψ
  have hW : IsSemisimple W.carrier := T.isSemisimple
  have hW₂ : IsSemisimple W₂.carrier := S.isSemisimple
  have hr : IsSemisimple (FinBimodCat.regular C).carrier := ‹IsSemisimple C.carrier›
  have hr' : IsSemisimple (FinBimodCat.regular C.mop).carrier := ‹IsSemisimple C.mop.carrier›
  have hI : IsSemisimple I.carrier := eI.isDeligneTensorProduct.isSemisimple
  have hJ : IsSemisimple J.carrier := eJ.isDeligneTensorProduct.isSemisimple
  have hI₂ : IsSemisimple I₂.carrier := eI₂.isDeligneTensorProduct.isSemisimple
  have hJ₂ : IsSemisimple J₂.carrier := eJ₂.isDeligneTensorProduct.isSemisimple
  let d : TensorCatC.Duality (finToCatC C) (finToCatC C.mop) :=
    { prod := finToCatC E'
      prodPresentation := finProductToCatC P'.swap
      prod' := finToCatC E
      prodPresentation' := finProductToCatC P.swap
      ev := finBimodToCatC co
      coev := finBimodToCatC P.evaluation
      zigzag := ⟨finToCatC W, finProductToCatC T'.swap, finProductToCatC T.swap,
        finProductToCatC U'.swap, finProductToCatC U.swap, finBimodToCatC J, finBimodToCatC I,
        finBimodToCatC Z, hT.swap, hU'.swap, hU.swap, ⟨finExternalProductToCatC eJ.swap⟩,
        ⟨finExternalProductToCatC eI.swap⟩, ⟨finCompositeToCatC hZ⟩,
        ⟨⟨eZ.hom, eZ.inv, eZ.unit, eZ.counit, eZ.left_triangle⟩⟩⟩
      zigzag' := ⟨finToCatC W₂, finProductToCatC S'.swap, finProductToCatC S.swap,
        finProductToCatC V'.swap, finProductToCatC V.swap, finBimodToCatC J₂,
        finBimodToCatC I₂, finBimodToCatC Z₂, hS.swap, hV₁'.swap, hV₁.swap,
        ⟨finExternalProductToCatC eJ₂.swap⟩, ⟨finExternalProductToCatC eI₂.swap⟩,
        ⟨finCompositeToCatC hZ₂⟩,
        ⟨⟨eZ₂.hom, eZ₂.inv, eZ₂.unit, eZ₂.counit, eZ₂.left_triangle⟩⟩⟩ }
  exact ⟨d, ⟨finAdjunctionChainToCatC c'⟩, ⟨finAdjunctionChainToCatC c⟩, h E P hE⟩

/-- Over the field with two elements some duality has an evaluation and a coevaluation in
infinite chains of adjunctions, while the coevaluation is not 2-dualizable. -/
theorem exists_duality_adjunctionChains_not_isTwoDualizable :
    ∃ (A A' : TensorCatC (ZMod 2)) (d : TensorCatC.Duality A A'),
      Nonempty (BimodCatC.AdjunctionChain d.ev) ∧
        Nonempty (BimodCatC.AdjunctionChain d.coev) ∧ ¬ d.coev.IsTwoDualizable := by
  let C := FinTensorCat.vecG (ZMod 2)
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)
  have hC : IsSemisimple C.carrier := (VecG.isFusion (k := ZMod 2) (ω := 1)).toIsSemisimple
  have hD : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  obtain ⟨d, hev, hcoev, hd⟩ := exists_duality_adjunctionChains C fun E P hE =>
    haveI : IsSemisimple P.evaluation.carrier := hC
    not_isTwoDualizable_evaluation_vecG Multiplicative.toAdd (fun _ _ => rfl)
      (g := Multiplicative.ofAdd 1) one_ne_zero P
  exact ⟨_, _, d, hev, hcoev, hd⟩

end HigherFusion
