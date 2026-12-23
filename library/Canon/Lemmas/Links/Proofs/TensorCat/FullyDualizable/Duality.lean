import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.DeligneProduct
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.CircleFactor
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable

/-!
# The duality of a finite tensor category and its monoidal opposite

The dual of a finite tensor category `C` is its monoidal opposite. The evaluation and the
coevaluation are the category `C` itself, on which the product of `C` and its monoidal opposite acts
from the left and from the right.

## Main results

* `Published.Links.IsFullyDualizable.tensorDuality`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

universe w

variable {k : Type w} [Field k] {C : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {E : FinTensorCat.{w, w, w + 1} k}
  (T : FinTensorCat.Product (FinTensorCat.ofOther C) (FinTensorCat.ofOther C).mop E)

/-- A Deligne product of a finite tensor category and its monoidal opposite is one in the sense of
`Canon.IsDeligneProduct`. -/
theorem isDeligneProduct_of_product : Canon.IsDeligneProduct k
    (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor C.carrier) ⋙ T.functor)) := by
  refine isDeligneProduct_iff.2 ?_
  have : (mopFunctor C.carrier).IsEquivalence :=
    (MonoidalOpposite.mopEquiv C.carrier).isEquivalence_functor
  exact @IsDeligneTensorProduct.precomp_of_isEquivalence k _ C.carrier _ _ _ C.carrier _ _ _
    C.carrier _ _ _ (FinTensorCat.ofOther C).mop.carrier _ _ _ E.carrier _ _ _ _
    T.isDeligneTensorProduct (𝟭 C.carrier) _ ⟨inferInstance, inferInstance, inferInstance⟩
    (mopFunctor C.carrier) this (isRightExactLinear_mopFunctor C.carrier)

/-- The regular bimodule category is its own inverse. -/
theorem satisfiesZigzag_regularBimodule (C : Canon.FiniteTensorCat.{w, w, w + 1} k) :
    Canon.SatisfiesZigzag (Canon.FiniteTensorCat.regularBimodule k C)
      (Canon.FiniteTensorCat.regularBimodule k C) :=
  let c := FinBimodCat.Composite.leftUnit (FinBimodCat.regular (FinTensorCat.ofOther C))
  ⟨c.toOther, c.isRelativeTensor_toOther⟩

/-- The action of a Deligne product on the evaluation restricts to the two-sided action,
coherently. -/
theorem isLeftFlipComparison_evaluation :
    @Canon.IsLeftFlipComparison k _ C C E.toOther T.functor T.monoidal
      (Canon.FiniteTensorCat.regularBimodule k C) T.evaluation.toOther
      CategoryTheory.Equivalence.refl fun c d m => (T.evaluationIso (c, mop d) m).symm := by
  let _ := T.monoidal
  let _ := FurtherProofs.TVRT.leftAct (FinTensorCat.ofOther C)
  let g := FurtherProofs.TVRT.evaluationLinearOver T
  refine ⟨fun {c c'} f d m => ?_, fun c {d d'} f m => ?_,
    fun c d {m m'} f => g.naturality_right (c, mop d) f,
    fun c c' d d' m => g.associativity (c, mop d) (c', mop d') m, g.unitality⟩
  · refine Eq.trans ?_ (g.naturality_left (Prod.mkHom f (𝟙 (mop d))) m)
    exact congrArg (· ≫ (T.evaluationIso (c', mop d) m).inv)
      (tensorHom_id (f ▷ (m : C.carrier)) d).symm
  · refine Eq.trans ?_ (g.naturality_left (Prod.mkHom (𝟙 c) f.mop) m)
    refine congrArg (· ≫ (T.evaluationIso (c, mop d') m).inv) ?_
    exact (id_tensorHom (c ⊗ m : C.carrier) f).symm.trans
      (congrArg (· ⊗ₘ f) (id_whiskerRight c (m : C.carrier)).symm)

/-- The action of a Deligne product on the coevaluation restricts to the two-sided action,
coherently. -/
theorem isRightFlipComparison_coevaluation :
    @Canon.IsRightFlipComparison k _ C C E.toOther T.functor T.monoidal
      (Canon.FiniteTensorCat.regularBimodule k C) T.swap.coevaluation.toOther
      CategoryTheory.Equivalence.refl fun c d m => (T.swap.coevaluationIso m (mop d, c)).symm := by
  let _ := T.monoidal
  let _ := FurtherProofs.TVRT.rightAct (FinTensorCat.ofOther C)
  let g := FurtherProofs.TVRT.coevaluationLinearOver T
  refine ⟨fun {c c'} f d m => ?_, fun c {d d'} f m => ?_,
    fun c d {m m'} f => g.naturality_left f (c, mop d),
    fun c c' d d' m => g.associativity m (c, mop d) (c', mop d'), g.unitality⟩
  · refine Eq.trans ?_ (g.naturality_right m (Prod.mkHom f (𝟙 (mop d))))
    refine congrArg (· ≫ (T.swap.coevaluationIso m (mop d, c')).inv) ?_
    exact (id_tensorHom (d ⊗ m : C.carrier) f).symm.trans
      (congrArg (· ⊗ₘ f) (id_whiskerRight d (m : C.carrier)).symm)
  · refine Eq.trans ?_ (g.naturality_right m (Prod.mkHom (𝟙 c) f.mop))
    exact congrArg (· ≫ (T.swap.coevaluationIso m (mop d', c)).inv) (tensorHom_id (f ▷ m) c).symm

/-- The duality between a finite tensor category and its monoidal opposite, in the sense of
`Canon.TensorDuality`: the evaluation and the coevaluation are the category itself. -/
noncomputable def tensorDuality : Canon.TensorDuality C where
  D := C
  P := E.toOther
  box := T.functor
  boxMonoidal := T.monoidal
  isDeligneProduct := isDeligneProduct_of_product T
  evFactors := Canon.FiniteTensorCat.regularBimodule k C
  coevFactors := Canon.FiniteTensorCat.regularBimodule k C
  zigzag := satisfiesZigzag_regularBimodule C
  zigzag_dual := satisfiesZigzag_regularBimodule C
  ev := T.evaluation.toOther
  evFlip := ⟨CategoryTheory.Equivalence.refl, fun c d m => (T.evaluationIso (c, mop d) m).symm,
    isLeftFlipComparison_evaluation T⟩
  coev := T.swap.coevaluation.toOther
  coevFlip := ⟨CategoryTheory.Equivalence.refl,
    fun c d m => (T.swap.coevaluationIso m (mop d, c)).symm,
    isRightFlipComparison_coevaluation T⟩

end Published.Links.IsFullyDualizable
