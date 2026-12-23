import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.LeftDual
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided

/-!
# Finite-dimensional modules over a Hopf algebra: braiding and duals

The official category `Hopf.FDRep k A` and the category `Canon.FinDimModule k A` of the proofs have
the same objects, packaged differently. The functor `Hopf.FDRep.toModule k A` repackages them. It is
an equivalence of monoidal categories and changes neither the spaces nor the linear maps. Here we
show that it keeps the braiding of a universal R-matrix and the duals on both sides.

## Main results

* `Published3.Links.toModule_map_braiding`: the braidings agree.
* `Published3.Links.exists_toModule_rightDual`, `Published3.Links.exists_toModule_leftDual`: the
  duals agree, with their evaluations and coevaluations.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Hopf.FDRep (toModule)
open scoped TensorProduct

namespace Published3.Links

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- **Braiding.** The monoidal equivalence that repackages representations as modules carries the
braiding of a universal R-matrix `R` on representations to the braiding of `R` on modules. -/
theorem toModule_map_braiding {R : A ⊗[k] A} (hR : Hopf.IsUniversalRMatrix k R)
    (M N : Hopf.FDRep k A) :
    letI := Hopf.FDRep.braidedCategory hR
    letI := Canon.FinDimModule.braidedCategory hR.toOther
    (toModule k A).map (β_ M N).hom =
      δ (toModule k A) M N ≫ (β_ ((toModule k A).obj M) ((toModule k A).obj N)).hom ≫
        μ (toModule k A) N M :=
  Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

variable [hS : Fact (Function.Bijective (HopfAlgebra.antipode k (A := A)))]

/-- **Right duals.** Repackaging carries the right dual of a representation to the right dual of
the module, with its evaluation and coevaluation. -/
theorem exists_toModule_rightDual (M : Hopf.FDRep k A) :
    letI := (Hopf.FDRep.rigidCategory (k := k) (A := A)).toRightRigidCategory
    letI := (Canon.FinDimModule.rigidCategory hS.out).toRightRigidCategory
    ∃ e : (toModule k A).obj Mᘁ ≅ ((toModule k A).obj M)ᘁ,
      e.hom ▷ (toModule k A).obj M ≫ ε_ ((toModule k A).obj M) ((toModule k A).obj M)ᘁ =
          μ (toModule k A) Mᘁ M ≫ (toModule k A).map (ε_ M Mᘁ) ≫ η (toModule k A) ∧
        ε (toModule k A) ≫ (toModule k A).map (η_ M Mᘁ) ≫ δ (toModule k A) M Mᘁ ≫
            (toModule k A).obj M ◁ e.hom =
          η_ ((toModule k A).obj M) ((toModule k A).obj M)ᘁ := by
  refine ⟨Canon.FinDimModule.isoMk (Iso.refl _) fun _ => LinearMap.ext fun _ => rfl, ?_, ?_⟩
  · exact Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
  · refine Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext_ring ?_
    show LinearMap.lTensor M.V LinearMap.id (coevaluation k M.V 1) = coevaluation k M.V 1
    rw [LinearMap.lTensor_id, LinearMap.id_apply]

/-- **Left duals.** Repackaging carries the left dual of a representation to the left dual of the
module, with its evaluation and coevaluation. -/
theorem exists_toModule_leftDual (M : Hopf.FDRep k A) :
    letI := (Hopf.FDRep.rigidCategory (k := k) (A := A)).toLeftRigidCategory
    letI := (Canon.FinDimModule.rigidCategory hS.out).toLeftRigidCategory
    ∃ e : (toModule k A).obj (ᘁM) ≅ (ᘁ((toModule k A).obj M)),
      (toModule k A).obj M ◁ e.hom ≫ ε_ (ᘁ((toModule k A).obj M)) ((toModule k A).obj M) =
          μ (toModule k A) M (ᘁM) ≫ (toModule k A).map (ε_ (ᘁM) M) ≫ η (toModule k A) ∧
        ε (toModule k A) ≫ (toModule k A).map (η_ (ᘁM) M) ≫ δ (toModule k A) (ᘁM) M ≫
            e.hom ▷ (toModule k A).obj M =
          η_ (ᘁ((toModule k A).obj M)) ((toModule k A).obj M) := by
  refine ⟨Canon.FinDimModule.isoMk (Iso.refl _) fun _ => LinearMap.ext fun _ => rfl, ?_, ?_⟩
  · exact Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
  · refine Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| LinearMap.ext_ring ?_
    show LinearMap.rTensor M.V LinearMap.id (Hopf.coevaluationFlip k M.V 1) =
      LinearMap.lTensor (Module.Dual k M.V) (Module.evalEquiv k M.V).symm.toLinearMap
        (coevaluation k (Module.Dual k M.V) 1)
    have h : (Module.evalEquiv k M.V).symm.toLinearMap ∘ₗ Module.Dual.eval k M.V = LinearMap.id :=
      LinearMap.ext (Module.evalEquiv k M.V).symm_apply_apply
    rw [LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.coevaluation_dual, LinearMap.lTensor,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, h, TensorProduct.map_id]
    rfl

end Published3.Links
