/-
The map of adic completions induced by a linear map depends linearly on the map.
-/
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Linearity of the induced map of adic completions

For an ideal `I` of a commutative ring `R`, the map `AdicCompletion.map I f` of `I`-adic
completions induced by an `R`-linear map `f : M → N` is additive and homogeneous in `f`.
-/

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The map of completions induced by a sum of two linear maps is the sum of the induced
maps. -/
theorem map_add_apply (f g : M →ₗ[R] N) (x : AdicCompletion I M) :
    map I (f + g) x = map I f x + map I g x := by
  refine AdicCompletion.ext fun n => ?_
  rw [map_val_apply, val_add_apply, map_val_apply, map_val_apply]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hm]
  simp [LinearMap.reduceModIdeal]

/-- The map of completions induced by a multiple of a linear map is the multiple of the induced
map. -/
theorem map_smul_apply (c : R) (f : M →ₗ[R] N) (x : AdicCompletion I M) :
    map I (c • f) x = c • map I f x := by
  refine AdicCompletion.ext fun n => ?_
  rw [map_val_apply, val_smul_apply, map_val_apply]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hm]
  simp [LinearMap.reduceModIdeal]

end AdicCompletion
