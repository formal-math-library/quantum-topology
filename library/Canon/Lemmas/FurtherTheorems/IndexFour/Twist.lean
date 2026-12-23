import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic

/-!
# Automorphisms of finite outer period

An automorphism `θ` of a factor has outer period `n` if `θ ^ n` is the first inner one of its
positive powers. A unitary `u` with `θ ^ n = Ad u` is then multiplied by `θ` with an `n`-th root of
unity `γ`, the obstruction of `θ`. The pair `(n, γ)` decides the standard invariant of the
subfactor `{x ⊕ θ x} ⊆ M₂(P)` of index four. For two involutions `σ`, `τ` the pair of `τ σ` decides
that of `P ^ σ ⊆ P ⋊ τ`.

## Main definitions

* `FurtherTheorems.IndexFour.HasTrivialCentre`: only the scalars are central.
* `FurtherTheorems.IndexFour.IsTwist`: an automorphism of outer period `n` with obstruction `γ`.
* `FurtherTheorems.IndexFour.IsInvolutionPair`: two outer involutions.
* `FurtherTheorems.IndexFour.IsDihedralTwist`: two outer involutions with a product of outer period
  `m ≥ 2`.
-/

namespace FurtherTheorems.IndexFour

/-- The centre of the algebra is trivial: an element that commutes with all others is a scalar. -/
def HasTrivialCentre (A : Type*) [Ring A] [Algebra ℂ A] : Prop :=
  ∀ z : A, (∀ x, z * x = x * z) → ∃ c : ℂ, z = c • 1

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The automorphism `θ` is free: only zero intertwines it with the identity. For an automorphism
of a factor this says that it is outer. -/
def IsFree (θ : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ a, (∀ x, x * a = a * θ x) → a = 0

/-- The automorphism `θ` has outer period `n`, its power `θ ^ n` is implemented by the unitary `u`,
and `θ u = γ u`. -/
structure IsTwist (θ : A ≃⋆ₐ[ℂ] A) (n : ℕ) (u : A) (γ : ℂ) : Prop where
  /-- The period is positive. -/
  pos : 0 < n
  /-- `u` is an isometry. -/
  star_mul_self : star u * u = 1
  /-- `u` is a coisometry. -/
  mul_star_self : u * star u = 1
  /-- `θ ^ n` is implemented by `u`. -/
  pow_apply : ∀ x, (θ ^ n) x = u * x * star u
  /-- The smaller powers of `θ` are outer. -/
  isFree : ∀ k, 0 < k → k < n → IsFree (θ ^ k)
  /-- The obstruction. -/
  apply_self : θ u = γ • u

/-- The involutions `σ` and `τ` are outer, and `w` is a unitary that `σ` changes to `-w`. -/
structure IsInvolutionPair (σ τ : A ≃⋆ₐ[ℂ] A) (w : A) : Prop where
  /-- `σ` is an involution. -/
  sigma_sigma : ∀ x, σ (σ x) = x
  /-- `τ` is an involution. -/
  tau_tau : ∀ x, τ (τ x) = x
  /-- `σ` is outer. -/
  isFree_sigma : IsFree σ
  /-- `τ` is outer. -/
  isFree_tau : IsFree τ
  /-- `w` is an isometry. -/
  star_mul_self : star w * w = 1
  /-- `w` is a coisometry. -/
  mul_star_self : w * star w = 1
  /-- `σ` changes the sign of `w`. -/
  sigma_apply : σ w = -w

/-- The outer involutions `σ` and `τ` have a product of outer period `m ≥ 2` with obstruction
`γ`. -/
structure IsDihedralTwist (σ τ : A ≃⋆ₐ[ℂ] A) (m : ℕ) (u w : A) (γ : ℂ) : Prop extends
    IsInvolutionPair σ τ w where
  /-- The product is an automorphism of outer period `m`. -/
  isTwist : IsTwist (τ * σ) m u γ
  /-- The period is not one. -/
  two_le : 2 ≤ m

end FurtherTheorems.IndexFour
