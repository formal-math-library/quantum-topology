/-
The braiding that a universal R-matrix gives: the official version and that on bundled modules.
-/
import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Hopf.FDRep.RMatrixBraiding
import Canon.Lemmas.SharedLemmasB.Proofs.RibbonElement
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided

/-!
# The braiding of a universal R-matrix on bundled modules

Finite-dimensional modules over a Hopf algebra are bundled in two ways, as `Hopf.FDRep k A` and as
`Canon.FinDimModule k A`. A module of the second kind is a representation with the same space and
the same action, and the braidings that a universal R-matrix gives on the two kinds are the same
linear maps.

## Main results

* `Published2.Links.HopfRep.braiding_eq_rMatrixBraiding`: the two braidings are equal.
* `Published2.Links.HopfRep.toModuleBraided`: repackaging is an equivalence of braided categories.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.HopfRep

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- A bundled module as a representation: the same space with the same action. -/
def repOf (M : Canon.FinDimModule k A) : Hopf.FDRep k A where
  V := M
  ρ := M.action

/-- The representation of a bundled module, repackaged as a bundled module, is this module. -/
theorem toModule_obj_repOf (M : Canon.FinDimModule k A) :
    (Hopf.FDRep.toModule k A).obj (repOf M) = M := rfl

/-- **The braidings of a universal R-matrix agree.** For every universal R-matrix `R` of a Hopf
algebra and all finite-dimensional modules `M` and `N`, the braiding `M ⊗ N ≅ N ⊗ M` of the bundled
modules and the official braiding of the representations are the same linear map. -/
theorem braiding_eq_rMatrixBraiding (hR : Canon.IsUniversalRMatrix R)
    (M N : Canon.FinDimModule k A) :
    (Canon.FinDimModule.braiding hR M N).hom.hom.hom.hom =
      (Hopf.FDRep.rMatrixBraiding (SharedLemmasB.isUniversalRMatrix_iff.1 hR)
        (repOf M) (repOf N)).hom.1 :=
  TensorProduct.ext' fun _ _ => rfl

/-- The equivalence of the two categories of finite-dimensional modules is braided for the two
braidings of a universal R-matrix. -/
@[instance_reducible]
def toModuleBraided (hR : Hopf.IsUniversalRMatrix k R) :
    letI := Hopf.FDRep.braidedCategory hR
    letI := Canon.FinDimModule.braidedCategory hR.toOther
    (Hopf.FDRep.toModule k A).Braided :=
  letI := Hopf.FDRep.braidedCategory hR
  letI := Canon.FinDimModule.braidedCategory hR.toOther
  { braided := fun _ _ => Canon.FinDimModule.hom_ext
      (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }

end Published2.Links.HopfRep

end
