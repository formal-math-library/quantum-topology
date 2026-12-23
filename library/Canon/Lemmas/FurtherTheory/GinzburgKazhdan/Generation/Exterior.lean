/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The action of a Lie algebra on its exterior algebra

An endomorphism of a vector space extends to a derivation of the exterior algebra.  For the brackets
with the elements of a Lie algebra this is a representation.

## Main definitions

* `exteriorDerivation f`: the derivation that extends `f`.
* `exteriorAction`: the action of a Lie algebra on its exterior algebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module

namespace FurtherTheory.GinzburgKazhdan.Generation

section Derivation

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- One step of the extension of an endomorphism to a derivation of the exterior algebra. -/
def exteriorDerivationStep (f : End K M) :
    M →ₗ[K] ExteriorAlgebra K M × ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
  ((LinearMap.mul K (ExteriorAlgebra K M)) ∘ₗ ExteriorAlgebra.ι K ∘ₗ f).compl₂
      (LinearMap.fst K _ _) +
    ((LinearMap.mul K (ExteriorAlgebra K M)) ∘ₗ ExteriorAlgebra.ι K).compl₂ (LinearMap.snd K _ _)

/-- The value of the step. -/
theorem exteriorDerivationStep_apply (f : End K M) (a : M)
    (w : ExteriorAlgebra K M × ExteriorAlgebra K M) : exteriorDerivationStep f a w =
      ExteriorAlgebra.ι K (f a) * w.1 + ExteriorAlgebra.ι K a * w.2 :=
  rfl

/-- The derivation of the exterior algebra that extends an endomorphism. -/
def exteriorDerivation (f : End K M) : End K (ExteriorAlgebra K M) :=
  CliffordAlgebra.foldr' 0 (exteriorDerivationStep f) (fun a w w' ↦ by
    rw [exteriorDerivationStep_apply, exteriorDerivationStep_apply, mul_add, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero, ← add_mul,
      ExteriorAlgebra.ι_add_mul_swap, zero_mul, zero_apply, zero_smul]) 0

/-- The derivation kills the unit. -/
theorem exteriorDerivation_one (f : End K M) :
    exteriorDerivation f (1 : ExteriorAlgebra K M) = 0 := by
  rw [← map_one (algebraMap K (ExteriorAlgebra K M))]
  exact (CliffordAlgebra.foldr'_algebraMap _ _ _ _ _).trans (smul_zero _)

/-- The Leibniz rule for a product with a vector. -/
theorem exteriorDerivation_ι_mul (f : End K M) (a : M) (w : ExteriorAlgebra K M) :
    exteriorDerivation f (ExteriorAlgebra.ι K a * w) =
      ExteriorAlgebra.ι K (f a) * w + ExteriorAlgebra.ι K a * exteriorDerivation f w :=
  CliffordAlgebra.foldr'_ι_mul _ _ _ _ _ _

/-- Two derivations of the exterior algebra agree if they agree on the vectors. -/
theorem exteriorDerivation_unique {f : End K M} {D : End K (ExteriorAlgebra K M)} (h1 : D 1 = 0)
    (hD : ∀ a w, D (ExteriorAlgebra.ι K a * w) =
      ExteriorAlgebra.ι K (f a) * w + ExteriorAlgebra.ι K a * D w) : D = exteriorDerivation f := by
  refine LinearMap.ext fun w ↦ ?_
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
    exact congrArg (r • ·) (exteriorDerivation_one f).symm
  | add w w' hw hw' => rw [map_add, map_add, hw, hw']
  | ι_mul w a hw => exact (hD a w).trans (by rw [hw, ← exteriorDerivation_ι_mul])

end Derivation

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The action of a Lie algebra on its exterior algebra: the derivation that extends `ad y`. -/
def exteriorAction : L →ₗ⁅K⁆ Module.End K (ExteriorAlgebra K L) where
  toFun y := exteriorDerivation (LieAlgebra.ad K L y)
  map_add' y z := (exteriorDerivation_unique (by simp [exteriorDerivation_one]) fun a w ↦ by
    simp only [LinearMap.add_apply, exteriorDerivation_ι_mul, map_add, add_mul, mul_add]
    abel).symm
  map_smul' c y := (exteriorDerivation_unique (by simp [exteriorDerivation_one]) fun a w ↦ by
    simp only [LinearMap.smul_apply, exteriorDerivation_ι_mul, map_smul, smul_add, RingHom.id_apply,
      smul_mul_assoc, mul_smul_comm]).symm
  map_lie' {y z} := (exteriorDerivation_unique (by
      simp [Ring.lie_def, exteriorDerivation_one]) fun a w ↦ by
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, exteriorDerivation_ι_mul,
      map_add, LieHom.map_lie, map_sub, sub_mul, mul_sub]
    abel).symm

/-- The action kills the unit. -/
theorem exteriorAction_one (y : L) : exteriorAction y (1 : ExteriorAlgebra K L) = 0 :=
  exteriorDerivation_one _

/-- The Leibniz rule for a product with a vector. -/
theorem exteriorAction_ι_mul (y a : L) (w : ExteriorAlgebra K L) :
    exteriorAction y (ExteriorAlgebra.ι K a * w) =
      ExteriorAlgebra.ι K ⁅y, a⁆ * w + ExteriorAlgebra.ι K a * exteriorAction y w :=
  exteriorDerivation_ι_mul _ a w

end FurtherTheory.GinzburgKazhdan.Generation
