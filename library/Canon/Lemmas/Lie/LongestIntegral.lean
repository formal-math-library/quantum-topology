import Canon.Lie.SimpleOfWeylIndex
import Canon.Lemmas.RootSystem.LongestReflectionUnique
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# The longest element of an integral Weyl group is unique

* `LieAlgebra.IsKilling.IsIntegralRoot.reflectionPerm`: the integral roots of a linear form are
  stable under their reflections.
* `LieAlgebra.IsKilling.IsLongestIntegral.unique`: at most one element of the integral Weyl group
  sends every positive integral root to a negative root.
-/

noncomputable section

open LieModule Module

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

/-- The integral roots of a linear form are stable under the reflections in them. -/
theorem IsIntegralRoot.reflectionPerm {l : Dual K H} {α β : H.root} (hα : IsIntegralRoot H l α)
    (hβ : IsIntegralRoot H l β) :
    IsIntegralRoot H l ((rootSystem H).reflectionPerm α β) := by
  obtain ⟨m, hm⟩ := hα
  obtain ⟨n, hn⟩ := hβ
  refine ⟨n - (rootSystem H).pairingIn ℤ α β * m, ?_⟩
  have h : (rootSystem H).coroot ((rootSystem H).reflectionPerm α β) =
      (rootSystem H).coroot β - (rootSystem H).pairing α β • (rootSystem H).coroot α := by
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  simp only [rootSystem_coroot_apply] at h
  rw [h, map_sub, map_smul, hn, hm, ← RootPairing.algebraMap_pairingIn (rootSystem H) ℤ α β]
  simp

/-- The integral Weyl group of a linear form has at most one longest element. -/
theorem IsLongestIntegral.unique {l : Dual K H} {w₁ w₂ : (rootSystem H).weylGroup}
    (h₁ : IsLongestIntegral H b l w₁) (h₂ : IsLongestIntegral H b l w₂) : w₁ = w₂ :=
  RootPairing.Base.eq_of_forall_not_isPos_smul (Q := IsIntegralRoot H l)
    (fun _ _ => IsIntegralRoot.reflectionPerm) h₁.1 h₂.1 h₁.2 h₂.2

end LieAlgebra.IsKilling

end
