/-
Ind-completion of central algebras in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Center
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndObjects

/-!
# Ind-completion of central algebras

* `HigherFusion.CentralAlgC.ind`: the ind-completion of a central algebra in finitely cocomplete
  categories is one in the presentable setting.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

namespace HigherFusion

variable {k : Type u} [Field k] {A B : BrTensorCatC k}

/-- The ind-completion of a central algebra. -/
noncomputable def CentralAlgC.ind (C : CentralAlgC A B) : CentralAlg A.ind B.ind where
  toTensCat := C.toTensorCatC.ind
  functor := centralFunctor C.functor
  monoidal := centralMonoidal C.functor
  isProdBraided := fun (X X' : IndDiagram A.carrier) (Y Y' : IndDiagram B.carrier) =>
    Center.ext _ _ (hom_ext fun i => ((rep_centralTensorator C.functor (X, Y) (X', Y') i.1.1 i.1.2
      i.2.1 i.2.2).comp (rep_uncurry_centralCurry_map C.functor
        (rep_braiding X X' i.1.1 i.2.1) (rep_braiding_inv Y' Y i.2.2 i.1.2))).eq rfl
        (congrArg Center.Hom.f (C.isProdBraided (X.F.obj i.1.1) (X'.F.obj i.2.1) (Y.F.obj i.1.2)
          (Y'.F.obj i.2.2))))
  isCocontinuousBilinear := (isCocontinuousBilinear_map₂ C.isRightExactBilinear).of_iso
    (Functor.currying.unitIso.app _)

end HigherFusion
