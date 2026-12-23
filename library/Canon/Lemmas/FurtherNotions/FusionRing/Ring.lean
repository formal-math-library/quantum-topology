/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The ring of a system of fusion numbers

Natural numbers `N x y z` for the elements of a finite set `L` are the structure constants of a
product on the free abelian group on `L`.

## Main definitions

* `FurtherNotions.FusionRing`: the free abelian group with the product `[x] [y] = ∑ z, N x y z [z]`.

## Main results

* `FurtherNotions.FusionRing.exists_ringEquiv`: the ring with a basis that has these structure
  constants.
-/

noncomputable section

open Module

namespace FurtherNotions

variable {L : Type*}

/-- **The fusion ring** of numbers `N x y z`: the free abelian group on `L`, with the product
`[x] [y] = ∑ z, N x y z [z]` of its basis. -/
def FusionRing (_N : L → L → L → ℕ) : Type _ :=
  L →₀ ℤ

namespace FusionRing

variable (N : L → L → L → ℕ)

/-- The product with the structure constants `N x y z`. -/
def product : (L →₀ ℤ) →ₗ[ℤ] (L →₀ ℤ) →ₗ[ℤ] L →₀ ℤ :=
  Finsupp.linearCombination ℤ fun x => Finsupp.linearCombination ℤ fun y =>
    ∑ᶠ z, N x y z • Finsupp.single z (1 : ℤ)

/-- The product of two basis elements has the fusion numbers as coefficients. -/
theorem product_single_single (x y : L) :
    product N (Finsupp.single x 1) (Finsupp.single y 1) =
      ∑ᶠ z, N x y z • Finsupp.single z (1 : ℤ) := by
  simp [product]

instance : AddCommGroup (FusionRing N) :=
  inferInstanceAs (AddCommGroup (L →₀ ℤ))

instance : NonUnitalNonAssocRing (FusionRing N) where
  mul a b := product N a b
  left_distrib a b c := map_add (product N a) b c
  right_distrib a b c := LinearMap.congr_fun (map_add (product N) a b) c
  zero_mul a := LinearMap.congr_fun (map_zero (product N)) a
  mul_zero a := map_zero (product N a)

/-- The element `[x]` of the basis. -/
def of (x : L) : FusionRing N :=
  Finsupp.single x (1 : ℤ)

variable {N}

/-- A commutative ring with a basis over the integers is the fusion ring of its structure
constants. -/
theorem exists_ringEquiv [Finite L] {R : Type*} [CommRing R]
    (b : Basis L ℤ R) (h : ∀ x y, b x * b y = ∑ᶠ z, N x y z • b z) :
    ∃ e : FusionRing N ≃+* R, ∀ x, e (of N x) = b x := by
  have hb : ∀ x, b.repr.symm (Finsupp.single x 1) = b x := fun x => b.repr_symm_single_one x
  have key : (product N).compr₂ b.repr.symm.toLinearMap =
      (LinearMap.mul ℤ R).compl₁₂ b.repr.symm.toLinearMap b.repr.symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.lhom_ext' fun y =>
      LinearMap.ext_ring ?_)
    change b.repr.symm (product N (Finsupp.single x 1) (Finsupp.single y 1)) =
      b.repr.symm (Finsupp.single x 1) * b.repr.symm (Finsupp.single y 1)
    rw [product_single_single, hb, hb, h, map_finsum _ (Set.toFinite _)]
    simp only [map_nsmul, hb]
  exact ⟨{ b.repr.symm.toAddEquiv with
    map_mul' := fun a b => LinearMap.congr_fun₂ key a b }, hb⟩

end FusionRing

end FurtherNotions
