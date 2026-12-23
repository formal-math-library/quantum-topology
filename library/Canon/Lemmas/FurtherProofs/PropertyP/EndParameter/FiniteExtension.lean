/-
Finite extensions of linear maps which are onto.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod

/-!
# Finite extensions of linear maps

Let `D` be a linear map of finite index and let `c` be a linear map from a space of finite dimension
`n` to the same space.  Let a linear map `D'` be onto, with an index which is at most that of `D`
plus `n`.  If an injective map carries the kernel of `(x, y) ↦ D x + c y` to that of `D'`, then the
former is onto, too.

## Main result

* `FurtherProofs.PropertyP.surjective_coprod_of_index_le`
-/

open Module Function

namespace FurtherProofs.PropertyP

variable {k X Y Z Y' : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z] [AddCommGroup Y'] [Module k Y']

/-- **Finite extensions which are onto**: the criterion. -/
theorem surjective_coprod_of_index_le {D : X →ₗ[k] Y} {D' : X →ₗ[k] Y'} (c : Z →ₗ[k] Y)
    [FiniteDimensional k D.ker] [FiniteDimensional k (Y ⧸ D.range)] [FiniteDimensional k D'.ker]
    (hD' : Surjective D') (hi : D'.index ≤ D.index + finrank k Z) (V : X × Z →ₗ[k] X)
    (hV : Injective V) (h : ∀ p, D p.1 + c p.2 = 0 → D' (V p) = 0) : Surjective (D.coprod c) := by
  set L := D.coprod c
  let W : L.ker →ₗ[k] D'.ker := V.restrict fun p hp => h p (by simpa [L] using hp)
  have hW : Injective W := fun p p' hp => Subtype.ext (hV (congrArg Subtype.val hp))
  have h1 : FiniteDimensional k L.ker := FiniteDimensional.of_injective W hW
  have h2 : D.range ≤ L.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), by simp [L]⟩
  have h3 : FiniteDimensional k (Y ⧸ L.range) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective h2)
  have h4 : finrank k ((X × Z) ⧸ (LinearMap.inl k X Z).range) = finrank k Z := by
    rw [LinearMap.range_inl]
    exact ((LinearMap.snd k X Z).quotKerEquivOfSurjective LinearMap.snd_surjective).finrank_eq
  have h5 : FiniteDimensional k ((X × Z) ⧸ (LinearMap.inl k X Z).range) := by
    rw [LinearMap.range_inl]
    exact Module.Finite.equiv
      ((LinearMap.snd k X Z).quotKerEquivOfSurjective LinearMap.snd_surjective).symm
  have h6 : (LinearMap.inl k X Z).ker = ⊥ := LinearMap.ker_eq_bot.2 LinearMap.inl_injective
  have h7 : FiniteDimensional k (LinearMap.inl k X Z).ker := by
    rw [h6]
    infer_instance
  have h8 := LinearMap.index_comp (f := LinearMap.inl k X Z) L
  rw [LinearMap.coprod_inl, LinearMap.index_of_injective (f := LinearMap.inl k X Z)
    LinearMap.inl_injective, h4] at h8
  have h9 := LinearMap.finrank_le_finrank_of_injective hW
  rw [LinearMap.index_of_surjective hD'] at hi
  rw [h8, LinearMap.index_eq_finrank_sub] at hi
  have h10 : finrank k (Y ⧸ L.range) = 0 := by omega
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    (finrank_zero_iff.1 h10))

end FurtherProofs.PropertyP
