/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Koszul complex of a subspace of a Lie algebra

Let `x : J → L` be a basis of a subspace `a` of `L`, and `ξ` linear forms on `L` dual to it.  The
polynomials in the variables `J` are the symmetric algebra of `a`; the Koszul differential takes a
homogeneous polynomial of degree `n + 1` with values in the exterior algebra of `L` to one of
degree `n`.

## Main definitions

* `Poly K J n`: homogeneous polynomials of degree `n`.
* `linearForm ξ v`: the variable of a vector `v` of the subspace.
* `derivPoly n j`: the derivative of a homogeneous polynomial.
* `polyAction x ξ n z`: the derivation that extends `ad z` on the subspace.
* `koszul x n`: the Koszul differential.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module TensorProduct MvPolynomial

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J]

variable (K J) in
/-- Homogeneous polynomials of degree `n`. -/
abbrev Poly (n : ℕ) : Type _ := homogeneousSubmodule J K n

/-- The derivative of a homogeneous polynomial. -/
def derivPoly (n : ℕ) (j : J) : Poly K J (n + 1) →ₗ[K] Poly K J n :=
  (pderiv j).toLinearMap.restrict fun p hp =>
    IsHomogeneous.pderiv (n := n + 1) (φ := p) hp

/-- The linear polynomial of a vector, with coordinates `ξ`. -/
def linearForm (ξ : J → Dual K L) (v : L) : MvPolynomial J K := ∑ k, ξ k v • X k

theorem isHomogeneous_linearForm (ξ : J → Dual K L) (v : L) : (linearForm ξ v).IsHomogeneous 1 :=
  Submodule.sum_mem (homogeneousSubmodule J K 1) fun k _ =>
    Submodule.smul_mem _ _ (isHomogeneous_X K k)

/-- The derivation of the polynomials that takes the variable `j` to `⁅z, x j⁆`. -/
def polyDerivation (x : J → L) (ξ : J → Dual K L) (z : L) :
    Derivation K (MvPolynomial J K) (MvPolynomial J K) :=
  mkDerivation K fun j => linearForm ξ ⁅z, x j⁆

theorem polyDerivation_apply (x : J → L) (ξ : J → Dual K L) (z : L) (p : MvPolynomial J K) :
    polyDerivation x ξ z p = ∑ j, linearForm ξ ⁅z, x j⁆ * pderiv j p := by
  classical
  suffices h : polyDerivation x ξ z = ∑ j, linearForm ξ ⁅z, x j⁆ • pderiv j by
    rw [h, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  refine derivation_ext fun i => ?_
  rw [polyDerivation, mkDerivation_X, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
    Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj.symm]
  · simp

theorem isHomogeneous_polyDerivation (x : J → L) (ξ : J → Dual K L) (z : L) {n : ℕ}
    {p : MvPolynomial J K} (hp : p.IsHomogeneous n) :
    (polyDerivation x ξ z p).IsHomogeneous n := by
  rw [polyDerivation_apply]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rcases n with _ | n
  · rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous J).2 hp), pderiv_C,
      mul_zero]
    exact isHomogeneous_zero ..
  · rw [add_comm]
    exact (isHomogeneous_linearForm ξ _).mul hp.pderiv

/-- The action of an element of `L` on the homogeneous polynomials. -/
def polyAction (x : J → L) (ξ : J → Dual K L) (n : ℕ) (z : L) : Module.End K (Poly K J n) :=
  (polyDerivation x ξ z).toLinearMap.restrict fun _ hp => isHomogeneous_polyDerivation x ξ z hp

/-- The Koszul differential. -/
def koszul (x : J → L) (n : ℕ) :
    Poly K J (n + 1) ⊗[K] ExteriorAlgebra K L →ₗ[K] Poly K J n ⊗[K] ExteriorAlgebra K L :=
  ∑ j, TensorProduct.map (derivPoly n j) (LinearMap.mulLeft K (ExteriorAlgebra.ι K (x j)))

end FurtherTheory.GinzburgKazhdan.Generation
