import Canon.Lemmas.Links3.Proofs.Hopf.PivotalModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensorHom
import Canon.Published3.TensorCat.PivotalDuality

/-!
# Contracting a representation with its dual

For a pivotal element `g` the proofs about quantum groups use the map
`M ⊗ (M* ⊗ N) ⟶ N`, `m ⊗ (φ ⊗ n) ↦ φ (g m) n`. It is the official right evaluation of `M` on the
first two factors, in the pivotal category of the representations.

## Main results

* `Published3.Links.PivotalContraction.toModule_map_rightEvaluation`: the morphisms agree.
* `Published3.Links.PivotalContraction.pivotalEval_eq`: the linear maps agree.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace Published3.Links.PivotalContraction

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- **The contraction.** Repackaging representations as modules carries the official right
evaluation of `M`, tensored with `N`, to `Canon.FinDimModule.pivotalContract`. -/
theorem toModule_map_rightEvaluation (hg : Hopf.IsPivotalElem k g) (M N : Hopf.FDRep k A) :
    letI := Hopf.FDRep.pivotalCategory hg
    (Hopf.FDRep.toModule k A).map
        ((α_ M (Mᘁ : Hopf.FDRep k A) N).inv ≫ rightEvaluation M ▷ N ≫ (λ_ N).hom) =
      Canon.FinDimModule.pivotalContract (isPivotalElem_iff_isPivotalElement.1 hg)
        ((Hopf.FDRep.toModule k A).obj M) ((Hopf.FDRep.toModule k A).obj N) :=
  Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext_threefold' fun _ _ _ => rfl

/-- **The linear map of the contraction.** `Canon.FinDimModule.pivotalEval` is the linear map of the
official right evaluation of `M`, tensored with `N`. -/
theorem pivotalEval_eq (hg : Hopf.IsPivotalElem k g) (M N : Hopf.FDRep k A) :
    letI := Hopf.FDRep.pivotalCategory hg
    Canon.FinDimModule.pivotalEval (isPivotalElem_iff_isPivotalElement.1 hg)
        ((Hopf.FDRep.toModule k A).obj M) ((Hopf.FDRep.toModule k A).obj N) =
      ((α_ M (Mᘁ : Hopf.FDRep k A) N).inv ≫ rightEvaluation M ▷ N ≫ (λ_ N).hom).1 :=
  congrArg (fun f => f.hom.hom.hom) (toModule_map_rightEvaluation hg M N).symm

end Published3.Links.PivotalContraction
