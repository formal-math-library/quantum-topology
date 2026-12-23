/-
The centred bimodule of endofunctors in the proofs and its official presentation.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.ModuleFunctorBimodule

/-!
# Endofunctors of a centred bimodule

The proofs on the Morita theory of braided tensor categories make the cocontinuous module functors
from a centred bimodule `M` to itself a centred bimodule from the target of `M` to itself.  It is
the official `Hom_C (M, M)`, where `C` is the source of `M`.

## Main definition

* `Published3.Links.EndomorphismBimodule.presentation`: the presentation by the evaluation.
-/

universe u

open CategoryTheory Limits PrTensor BraidedDualizability Canon.Bridge.PrTensorCells

namespace Published3.Links.EndomorphismBimodule

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : Canon.CentralAlgebra (br A) (br B)}
  (M : Canon.CenteredBimodule C D)
  [LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
  [IsLocallyPresentable.{u}
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))]

/-- **Endofunctors as a centred bimodule.**  The centred bimodule of the cocontinuous module
functors from `M` to itself is the official one, presented by the evaluation. -/
noncomputable def presentation : ModuleFunctorPresentation ((centeredBimoduleEquiv C D).symm M)
    ((centeredBimoduleEquiv C D).symm M) ((centeredBimoduleEquiv D D).symm M.endomorphisms) :=
  ModuleFunctorBimodule.presentation M M

end Published3.Links.EndomorphismBimodule
