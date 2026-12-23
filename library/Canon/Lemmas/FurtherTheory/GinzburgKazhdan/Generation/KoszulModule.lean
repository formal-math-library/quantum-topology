/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.TwistedExterior
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.TwistedPoly

/-!
# The Koszul complex as a complex of representations

The parabolic subalgebra of `θ` acts on the terms of the Koszul complex of a stable subspace.  The
terms, with the action twisted by a character, are finite-dimensional representations with weights.

## Main definitions

* `tensorRep`: the tensor product of two representations, twisted by a character.
* `polyRep`: the polynomials of a stable subspace.
* `koszulRep`: the terms of the Koszul complex.

## Main results

* `span_weight_koszulRep`: the terms are spanned by weight vectors.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling MvPolynomial TensorProduct

namespace FurtherTheory.GinzburgKazhdan.Generation

/-- The homogeneous polynomials of one degree as a group. -/
abbrev addCommGroupPoly (K J : Type*) [Field K] (n : ℕ) : AddCommGroup (Poly K J n) :=
  Submodule.addCommGroup _

attribute [local instance] addCommGroupPoly

section Tensor

variable {K P M N : Type*} [Field K] [LieRing P] [LieAlgebra K P] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The tensor product of two representations, twisted by a character. -/
def tensorRep (ρ : P →ₗ⁅K⁆ Module.End K M) (σ : P →ₗ⁅K⁆ Module.End K N) (χ : Dual K P)
    (hχ : ∀ y z : P, χ ⁅y, z⁆ = 0) : P →ₗ⁅K⁆ Module.End K (M ⊗[K] N) :=
  let T : P →ₗ[K] Module.End K (M ⊗[K] N) := (LinearMap.rTensorHom N).comp ρ.toLinearMap +
    (LinearMap.lTensorHom M).comp σ.toLinearMap + χ.smulRight 1
  { T with
    map_lie' := fun {y z} => TensorProduct.ext' fun p w => by
      have h (z : P) (p : M) (w : N) : T z (p ⊗ₜ[K] w) =
        ρ z p ⊗ₜ w + p ⊗ₜ σ z w + χ z • p ⊗ₜ w := rfl
      change T ⁅y, z⁆ (p ⊗ₜ w) = T y (T z (p ⊗ₜ w)) - T z (T y (p ⊗ₜ w))
      simp only [h, map_add, map_smul, LieHom.map_lie, hχ, zero_smul, sub_tmul, tmul_sub,
        LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply]
      module }

theorem tensorRep_tmul (ρ : P →ₗ⁅K⁆ Module.End K M) (σ : P →ₗ⁅K⁆ Module.End K N) (χ : Dual K P)
    (hχ : ∀ y z : P, χ ⁅y, z⁆ = 0) (z : P) (p : M) (w : N) :
    tensorRep ρ σ χ hχ z (p ⊗ₜ w) = ρ z p ⊗ₜ w + p ⊗ₜ σ z w + χ z • p ⊗ₜ w := rfl

end Tensor

section Poly

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J]

instance finiteDimensional_poly (n : ℕ) : FiniteDimensional K (Poly K J n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg J K n)

instance finiteDimensional_exteriorAlgebra [FiniteDimensional K L] :
    FiniteDimensional K (ExteriorAlgebra K L) :=
  Module.Finite.of_basis (finBasis K L).ExteriorAlgebra

omit [Fintype J] in
/-- The homogeneous polynomials are spanned by the monomials. -/
theorem span_monomial (n : ℕ) :
    Submodule.span K {q : Poly K J n | ∃ s c, (q : MvPolynomial J K) = monomial s c} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun q => ?_
  have hdeg (s : (q : MvPolynomial J K).support) : s.1.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact q.2 (mem_support_iff.1 s.2)
  have hq : q = ∑ s ∈ (q : MvPolynomial J K).support.attach, (⟨monomial s.1 (coeff s.1 q.1),
      isHomogeneous_monomial _ (hdeg s)⟩ : Poly K J n) := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach _ fun s ↦ monomial s (coeff s q.1)]
    exact q.1.as_sum)
  rw [hq]
  exact sum_mem fun s _ => Submodule.subset_span ⟨_, _, rfl⟩

variable [DecidableEq J] {x : J → L} {ξ : J → Dual K L}

/-- The polynomials of a subspace, as a representation of a Lie algebra that preserves it. -/
def polyRep (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0) {P : LieSubalgebra K L}
    (hx : ∀ z ∈ P, ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x)) (n : ℕ) :
    P →ₗ⁅K⁆ Module.End K (Poly K J n) where
  toFun z := polyAction x ξ n z
  map_add' y z := LinearMap.ext fun p => Subtype.ext (by
    change polyDerivation x ξ (y + z : L) (p : MvPolynomial J K) =
      polyDerivation x ξ y (p : MvPolynomial J K) + polyDerivation x ξ z (p : MvPolynomial J K)
    simp only [polyDerivation_apply, add_lie, linearForm_add, add_mul, Finset.sum_add_distrib])
  map_smul' c z := LinearMap.ext fun p => Subtype.ext (by
    change polyDerivation x ξ (c • z : L) (p : MvPolynomial J K) =
      c • polyDerivation x ξ z (p : MvPolynomial J K)
    simp only [polyDerivation_apply, smul_lie, linearForm_smul, smul_mul_assoc, Finset.smul_sum])
  map_lie' {y z} := polyAction_lie hξ n (hx y y.2) (hx z z.2)

end Poly

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {θ : H} {κ : Dual K H} {J : Type*} [Fintype J] [DecidableEq J] {x : J → L} {ξ : J → Dual K L}

/-- A term of the Koszul complex, as a representation of the parabolic subalgebra twisted by a
character. -/
def koszulRep (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hx : ∀ z ∈ parabolic (K := K) (θ : L), ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x))
    (hκ : ∀ y ∈ parabolic (K := K) (θ : L), ∀ z ∈ parabolic (K := K) (θ : L),
      cartanForm κ ⁅y, z⁆ = 0) (n : ℕ) :
    parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K (Poly K J n ⊗[K] ExteriorAlgebra K L) :=
  tensorRep (polyRep hξ hx n) (exteriorAction.comp (parabolic (K := K) (θ : L)).incl)
    (cartanForm κ ∘ₗ (parabolic (K := K) (θ : L)).toSubmodule.subtype) fun y z => hκ y y.2 z z.2

/-- The terms of the Koszul complex are spanned by weight vectors. -/
theorem span_weight_koszulRep (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hx : ∀ z ∈ parabolic (K := K) (θ : L), ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x))
    (hκ : ∀ y ∈ parabolic (K := K) (θ : L), ∀ z ∈ parabolic (K := K) (θ : L),
      cartanForm κ ⁅y, z⁆ = 0) (n : ℕ) {β : J → Dual K H}
    (hβ : ∀ j (h : H), ⁅(h : L), x j⁆ = β j h • x j) :
    Submodule.span K {y | ∃ μ : Dual K H, ∀ h : H,
      koszulRep hξ hx hκ n ⟨h, coe_mem_parabolic h⟩ y = μ h • y} = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← span_monomial,
    ← span_exteriorMonomial (K := K) (span_casimirFamily (H := H)), Submodule.map₂_span_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨p, ⟨s, c, hp⟩, _, ⟨l, rfl⟩, rfl⟩
  refine ⟨∑ j, s j • β j + (l.map casimirWeight).sum + κ, fun h => ?_⟩
  have hp' : polyRep hξ hx n ⟨h, coe_mem_parabolic h⟩ p = (∑ j, s j • β j) h • p :=
    Subtype.ext (by
      change polyDerivation x ξ (h : L) (p : MvPolynomial J K) =
        (∑ j, s j • β j) h • (p : MvPolynomial J K)
      rw [hp, polyDerivation_monomial hξ fun j ↦ hβ j h]
      simp [LinearMap.sum_apply])
  refine (tensorRep_tmul _ _ _ _ _ p _).trans ?_
  change polyRep hξ hx n ⟨h, coe_mem_parabolic h⟩ p ⊗ₜ[K] exteriorMonomial (casimirFamily H) l +
    p ⊗ₜ[K] exteriorAction (h : L) (exteriorMonomial (K := K) (casimirFamily H) l) +
      cartanForm κ (h : L) • p ⊗ₜ[K] exteriorMonomial (casimirFamily H) l = _
  rw [hp', exteriorAction_exteriorMonomial, cartanForm_coe, tmul_smul, ← smul_tmul', ← add_smul,
    ← add_smul]
  rfl

end FurtherTheory.GinzburgKazhdan.Generation
