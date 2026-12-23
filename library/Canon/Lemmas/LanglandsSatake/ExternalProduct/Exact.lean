import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ExactFactors
import Canon.Lemmas.LanglandsSatake.SmoothProduct

/-!
# The external product is linear in each variable

On smooth schemes over a field of characteristic zero `M ⊠ N` is linear in each of the two modules.

## Main results

* `LanglandsSatake.linear_externalProduct_flip`
* `LanglandsSatake.linear_externalProduct_obj`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

/-- `M ⊠ (-)` is linear. -/
instance linear_externalProduct_obj (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((externalProduct X Y).obj M).Linear k :=
  haveI := smooth_prod X Y
  haveI := linear_transferPullback (prod.snd : X ⨯ Y ⟶ Y)
  haveI := (linear_tensorFunctor
    ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.obj M)).1
  (nonempty_externalProduct_obj_iso M).elim fun e => Functor.linear_of_iso k e.symm

/-- `(-) ⊠ N` is linear. -/
instance linear_externalProduct_flip (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).flip.obj N).Linear k :=
  haveI := smooth_prod X Y
  haveI := linear_transferPullback (prod.fst : X ⨯ Y ⟶ X)
  haveI := (linear_tensorFunctor
    ((transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj N)).2
  (nonempty_externalProduct_flip_obj_iso N).elim fun e => Functor.linear_of_iso k e.symm

end LanglandsSatake

end
