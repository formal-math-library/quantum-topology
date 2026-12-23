import Canon.Other.Proofs.HopfAlgebra.NegligibleModule
import Canon.Published3.Hopf.NegligibleRep

/-!
# Negligible modules and negligible representations

A module over a Hopf algebra with a pivotal element is negligible exactly when the representation
by which the algebra acts on it is.
-/

namespace Published3.Links.NegligibleModule

variable {k H M : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  [Module H M] [IsScalarTower k H M] [Module.Free k M] [Module.Finite k M]

/-- A module is negligible exactly when the representation given by the action is. -/
theorem isNegligibleModule_iff {g : H} (hg : Canon.IsPivotalElement k g) :
    Canon.IsNegligibleModule hg M ↔ Published3.IsNegligibleRep (Algebra.lsmul k k M) g := by
  refine ⟨fun h f hf => ?_, fun h f => h (f.restrictScalars k) fun a => ?_⟩
  · exact h
      { toFun := f, map_add' := map_add f, map_smul' := fun a m => DFunLike.congr_fun (hf a) m }
  · ext m
    exact map_smul f a m

end Published3.Links.NegligibleModule
