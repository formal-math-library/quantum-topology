/-
Bijective linear maps of finite dimensional spaces.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bijective linear maps of finite dimensional spaces

## Main results

* `KnotContact.isInvertible_of_bijective`: they have continuous inverses.
-/

namespace KnotContact

/-- A bijective linear map of finite dimensional spaces is invertible. -/
theorem isInvertible_of_bijective {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E →L[𝕜] F} (hf : Function.Bijective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv, rfl⟩

end KnotContact
