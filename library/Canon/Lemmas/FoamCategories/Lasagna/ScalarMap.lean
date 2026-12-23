/-
Chain maps that are integer multiples of the identity.
-/
import Canon.FoamCategories.Lasagna.LinkHomology

/-!
# Multiples of the identity

* `FoamCat.scalarMap N D a`: the chain map of `D` to itself that is `a` times the identity.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The chain map that is a given integer multiple of the identity. -/
noncomputable def scalarMap (N : ℕ) (D : DrawnDiagram) (a : ℤ) : GradedChainMap N D D 0 where
  toFun _ := a • LinearMap.id
  comm i i' := by rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
  shifts i j x hx := by
    rw [add_zero, LinearMap.smul_apply, LinearMap.id_apply]
    exact zsmul_mem hx a

end FoamCat
