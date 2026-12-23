import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Linear isomorphisms of `ℝ^1` and the generator of `H^1(ℝ^1, ℝ^1 ∖ 0)`

A class of `H^1(ℝ^1, ℝ^1 ∖ 0; R)` is fixed by its value on the path from `-1` to `1`.  So a linear
isomorphism of `ℝ^1` pulls the generator `e_1` back to `e_1` if it preserves the orientations,
and to `-e_1` if it reverses them.
-/

namespace FurtherProofs.DInvariant

/-- A continuous linear equivalence maps the complement of the origin into the complement of the
origin. -/
theorem ContinuousLinearEquiv.mapsTo_compl_zero {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] (φ : V ≃L[ℝ] W) :
    Set.MapsTo (⟨φ, φ.continuous⟩ : C(V, W)) ({0}ᶜ : Set V) ({0}ᶜ : Set W) :=
  fun _ hv h0 => hv (φ.map_eq_zero_iff.1 h0)

end FurtherProofs.DInvariant
