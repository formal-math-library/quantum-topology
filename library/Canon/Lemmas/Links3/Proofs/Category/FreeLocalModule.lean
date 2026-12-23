import Canon.Lemmas.Links3.Proofs.Category.LocalModules
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalRetract

/-!
# Free local modules

An object `X` that centralizes a commutative algebra `A` generates a free local module over `A`. In
the proofs it is a free right module with the identity as idempotent; the underlying local module is
the official free local module `X ⊗ A`.
-/

universe v u

noncomputable section

namespace Published3.Links.LocalModules

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q]
  [IsIdempotentComplete Q] {A : Q} [MonObj A] [IsCommMonObj A]

/-- The free local module of the proofs on an object that centralizes the algebra is, as a right
module, the official free local module. -/
def ofCentralizesIso (X : Q) (h : Canon.Centralizes X A) :
    toRight ((functor A).obj (Canon.LocalModules.ofCentralizes X h)) ≅
      TensorCat.LocalMod.free A X h :=
  TensorCat.LocalMod.isoMk
    { hom := ι (Canon.LocalModules.ofCentralizes X h).obj
      inv := π (Canon.LocalModules.ofCentralizes X h).obj
      hom_inv_id := ι_π _
      inv_hom_id := π_ι _ }
    ((congrArg (· ≫ _) (rightAct_toMod _)).trans (act_ι _))

end Published3.Links.LocalModules
