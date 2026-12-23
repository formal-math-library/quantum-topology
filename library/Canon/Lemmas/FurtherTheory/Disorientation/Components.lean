/-
Connected components named by a locally constant function.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Naming connected components

A locally constant function with connected fibres names the connected components of a space.

## Main definition

* `FurtherTheory.Disorientation.componentsEquiv`: the bijection from the components to the values.
-/

open Set Topology

namespace FurtherTheory.Disorientation

variable {X ι : Type*} [TopologicalSpace X]

/-- The connected components of a space correspond to the values of a locally constant function all
of whose fibres are connected. -/
noncomputable def componentsEquiv (f : X → ι) (hf : IsLocallyConstant f)
    (hc : ∀ i, IsConnected (f ⁻¹' {i})) : ConnectedComponents X ≃ ι :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (U := fun i => f ⁻¹' {i})
    (fun i => hf.isClopen_fiber i)
    (fun _ _ hij => disjoint_left.2 fun _ hx hy => hij (hx.symm.trans hy))
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨f x, rfl⟩) hc

/-- The component of a point corresponds to the value there. -/
theorem componentsEquiv_mk (f : X → ι) (hf : IsLocallyConstant f)
    (hc : ∀ i, IsConnected (f ⁻¹' {i})) (x : X) : componentsEquiv f hf hc (.mk x) = f x :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ x rfl

end FurtherTheory.Disorientation
