/-
The twist of the finite-dimensional modules of a ribbon Hopf algebra.
-/
import Canon.Bridge.Proofs.Hopf.FDRepRibbon
import Canon.Hopf.FDRep.RibbonTwist

/-!
# The twist of the modules of a ribbon Hopf algebra

The proofs on ribbon Hopf algebras give the category of finite-dimensional modules a twist. The
equivalence from the finite-dimensional representations to the modules carries the ribbon twist
to it.

## Main results

* `Published3.Links.toModule_map_ribbonTwist`: the two twists agree, on every representation.
-/

universe u v

namespace Published3.Links

open CategoryTheory Hopf
open scoped TensorProduct

/-- The equivalence from representations to modules carries the ribbon twist to the twist of the
proofs. -/
theorem toModule_map_ribbonTwist {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) (X : FDRep k A) :
    (FDRep.toModule k A).map ((FDRep.ribbonTwist hv).1.hom.app X) =
      (FDRep.moduleTwist hv).hom.app ((FDRep.toModule k A).obj X) := by
  refine Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext ?_)
  change X.ρ (Ring.inverse v) = X.ρ (Canon.FinDimModule.ribbonInv hv.toOther)
  rw [hv.ringInverse_eq]
  rfl

end Published3.Links
