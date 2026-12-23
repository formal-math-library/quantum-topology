import Canon.Lemmas.Links3.Proofs.HigherCategory.CenteredBimodule
import Canon.Lemmas.Links3.Proofs.PrTensor.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.PrTensor.CompactCentered

/-!
# Finite semisimple centred bimodules

The proofs on the Morita theory of braided fusion categories bundle the centred bimodule categories
that are finite semisimple, with the centred bimodule functors that preserve compact objects.

## Main definitions

* `semisimpleEquiv`: they are the official centred bimodule categories that are finite semisimple.
* `homEquiv`: their functors are the 1-morphisms of the official 2-category `Hom(C, D)`.
-/

universe u

open CategoryTheory Canon.Bridge.PrTensorCells BraidedDualizability

namespace Published3.Links.SemisimpleBimodules

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- **Finite semisimple centred bimodules** are the centred bimodule categories whose underlying
categories are finite semisimple. -/
noncomputable def semisimpleEquiv :
    {M : PrTensor.CenteredBimod C D // PrTensor.IsFiniteSemisimple k M.carrier} ≃
      Canon.FiniteSemisimpleBimodule (alg C) (alg D) where
  toFun M := ⟨centeredBimodEquiv C D M.1, (PresentableFusion.isTwo_iff M.1).1 M.2⟩
  invFun M := ⟨(centeredBimodEquiv C D).symm M.toCenteredBimodule,
    Closure.isFiniteSemisimple_of_ind M.isFiniteSemisimple⟩
  left_inv M := Subtype.ext ((centeredBimodEquiv C D).symm_apply_apply M.1)
  right_inv M := (Canon.FiniteSemisimpleBimodule.mk.injEq _ _ _ _).mpr
    ((centeredBimodEquiv C D).apply_symm_apply M.toCenteredBimodule)

/-- **The functors of finite semisimple centred bimodules** are the centred bimodule functors that
preserve compact objects, the 1-morphisms of the 2-category `Hom(C, D)`. -/
noncomputable def homEquiv
    (M N : {M : PrTensor.CenteredBimod C D // PrTensor.IsFiniteSemisimple k M.carrier}) :
    (PrTensor.CompactCenteredBimod.of M.1 ⟶ PrTensor.CompactCenteredBimod.of N.1) ≃
      Canon.FiniteSemisimpleBimodule.Hom (semisimpleEquiv M) (semisimpleEquiv N) where
  toFun F := ⟨centeredHom F.obj, F.property⟩
  invFun F := ⟨centeredHomBack F.toHom, F.compactPreserving⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.SemisimpleBimodules
