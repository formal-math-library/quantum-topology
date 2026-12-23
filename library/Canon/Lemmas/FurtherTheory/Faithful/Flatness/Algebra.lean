/-
The algebra behind the projective flatness of Hitchin's connection.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The curvature of Hitchin's connection has order at most one

The functions on a family of Kähler manifolds with one symplectic form and varying complex
structures are a commutative algebra `A` with a Poisson bracket.  The operators `D_σ` and `D_τ` on
the sections of a line bundle are covariant derivatives along the two parameters; their commutator
with a holomorphic function `φ` is `∂_σ φ` plus a multiple of the Lie derivative along the
`(1, 0)`-part of the Hamiltonian vector field of `∂_σ φ`.  The Jacobi identity for the
bracket then shows that the commutator of `D_σ` and `D_τ` has order at most one on holomorphic
functions.

## Main definitions

* `FurtherTheory.Faithful.PolarisedBracket`: the functions of such a family, with their bracket.

## Main result

* `FurtherTheory.Faithful.PolarisedBracket.lie_lie_lie_eq_zero`.
-/

namespace FurtherTheory.Faithful

/-- The data of a family of polarised symplectic manifolds, in terms of the algebra `A` of its
functions: the Poisson bracket, the `(1, 0)`-part of the Hamiltonian vector field of a function, the
set `hol` of holomorphic functions, and the Lie algebra of the vector fields of type `(1, 0)`. -/
structure PolarisedBracket (𝕜 A : Type*) [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A] where
  /-- The Poisson bracket. -/
  bracket : A →ₗ[𝕜] A →ₗ[𝕜] A
  /-- The vector fields of type `(1, 0)`. -/
  fields : LieSubalgebra 𝕜 (Derivation 𝕜 A A)
  /-- The holomorphic functions. -/
  hol : Set A
  /-- The `(1, 0)`-part of the Hamiltonian vector field. -/
  ham : A → Derivation 𝕜 A A
  jacobi : ∀ f h l, bracket f (bracket h l) = bracket (bracket f h) l + bracket h (bracket f l)
  ham_mem : ∀ f, ham f ∈ fields
  ham_hol : ∀ f ∈ hol, ham f = 0
  bracket_eq : ∀ f h, bracket f h = ham f h - ham h f
  eq_zero_of_hol : ∀ X ∈ fields, (∀ f ∈ hol, X f = 0) → X = 0

namespace PolarisedBracket

variable {𝕜 A R : Type*} [CommRing 𝕜] [CommRing A] [Algebra 𝕜 A] [Ring R] [Algebra 𝕜 R]
  (K : PolarisedBracket 𝕜 A)

/-- The bracket with a holomorphic function is the derivative along a field of type `(1, 0)`. -/
theorem ham_apply {f h : A} (hh : h ∈ K.hol) : K.ham f h = K.bracket f h := by
  rw [K.bracket_eq, K.ham_hol h hh, Derivation.zero_apply, sub_zero]

/-- The bracket is skew. -/
theorem bracket_swap (f h : A) : K.bracket f h = -K.bracket h f := by
  rw [K.bracket_eq, K.bracket_eq h f, neg_sub]

variable {K} {σ τ : A →ₗ[𝕜] A}

/-- The identity of vector fields behind flatness: the Jacobi identity. -/
theorem lie_ham_sub_lie_ham (hστ : ∀ f, σ (τ f) = τ (σ f))
    (hσ : ∀ f h, σ (K.bracket f h) = K.bracket (σ f) h + K.bracket f (σ h))
    (hτ : ∀ f h, τ (K.bracket f h) = K.bracket (τ f) h + K.bracket f (τ h))
    (hσ_hol : ∀ f ∈ K.hol, ∀ h ∈ K.hol, K.bracket (σ f) h ∈ K.hol)
    (hτ_hol : ∀ f ∈ K.hol, ∀ h ∈ K.hol, K.bracket (τ f) h ∈ K.hol)
    {φ χ : A} (hφ : φ ∈ K.hol) (hχ : χ ∈ K.hol) :
    ⁅K.ham (σ φ), K.ham (τ χ)⁆ - ⁅K.ham (τ φ), K.ham (σ χ)⁆ =
      K.ham (τ (K.bracket (σ φ) χ)) - K.ham (σ (K.bracket (τ φ) χ)) := by
  rw [← sub_eq_zero]
  refine K.eq_zero_of_hol _ (sub_mem (sub_mem ?_ ?_) (sub_mem (K.ham_mem _) (K.ham_mem _)))
    fun ψ hψ => ?_
  · exact K.fields.lie_mem (K.ham_mem _) (K.ham_mem _)
  · exact K.fields.lie_mem (K.ham_mem _) (K.ham_mem _)
  simp only [Derivation.sub_apply, Derivation.commutator_apply, K.ham_apply hψ,
    K.ham_apply (hσ_hol _ hχ _ hψ), K.ham_apply (hτ_hol _ hχ _ hψ),
    K.ham_apply (hσ_hol _ hφ _ hψ), K.ham_apply (hτ_hol _ hφ _ hψ), hσ, hτ, hστ, map_add,
    LinearMap.add_apply, K.jacobi (σ φ) (τ χ) ψ, K.jacobi (τ φ) (σ χ) ψ]
  abel

/-- Two operators whose commutator with every holomorphic function `φ` is `∂φ` plus a multiple of
the Lie derivative along the `(1, 0)`-part of the Hamiltonian field of `∂φ` have a commutator of
order at most one. -/
theorem lie_lie_lie_eq_zero (m : A →ₐ[𝕜] R) (L : Derivation 𝕜 A A →ₗ[𝕜] R)
    (hLm : ∀ X ∈ K.fields, ∀ f, ⁅L X, m f⁆ = m (X f))
    (hL : ∀ X ∈ K.fields, ∀ Y ∈ K.fields, ⁅L X, L Y⁆ = L ⁅X, Y⁆)
    (hστ : ∀ f, σ (τ f) = τ (σ f))
    (hσ : ∀ f h, σ (K.bracket f h) = K.bracket (σ f) h + K.bracket f (σ h))
    (hτ : ∀ f h, τ (K.bracket f h) = K.bracket (τ f) h + K.bracket f (τ h))
    (hσ_hol : ∀ f ∈ K.hol, ∀ h ∈ K.hol, K.bracket (σ f) h ∈ K.hol)
    (hτ_hol : ∀ f ∈ K.hol, ∀ h ∈ K.hol, K.bracket (τ f) h ∈ K.hol)
    {Dσ Dτ : R} {c : 𝕜} (hDσ : ∀ f ∈ K.hol, ⁅Dσ, m f⁆ = m (σ f) - c • L (K.ham (σ f)))
    (hDτ : ∀ f ∈ K.hol, ⁅Dτ, m f⁆ = m (τ f) - c • L (K.ham (τ f)))
    {φ χ : A} (hφ : φ ∈ K.hol) (hχ : χ ∈ K.hol) : ⁅⁅⁅Dσ, Dτ⁆, m φ⁆, m χ⁆ = 0 := by
  have sl : ∀ a b e : R, ⁅a - b, e⁆ = ⁅a, e⁆ - ⁅b, e⁆ := fun a b e => by
    simp only [Ring.lie_def]; noncomm_ring
  have ls : ∀ a b e : R, ⁅a, b - e⁆ = ⁅a, b⁆ - ⁅a, e⁆ := fun a b e => by
    simp only [Ring.lie_def]; noncomm_ring
  have cl : ∀ (r : 𝕜) (a b : R), ⁅r • a, b⁆ = r • ⁅a, b⁆ := fun r a b => by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  have lc : ∀ (r : 𝕜) (a b : R), ⁅a, r • b⁆ = r • ⁅a, b⁆ := fun r a b => by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hm : ∀ f h, ⁅m f, m h⁆ = 0 := fun f h => by
    rw [Ring.lie_def, ← map_mul, ← map_mul, mul_comm, sub_self]
  have hmL : ∀ X ∈ K.fields, ∀ f, ⁅m f, L X⁆ = -m (X f) := fun X hX f => by
    rw [← hLm X hX, Ring.lie_def, Ring.lie_def, neg_sub]
  have h1 : ∀ f ∈ K.hol, ∀ h ∈ K.hol, ⁅⁅Dσ, m f⁆, m h⁆ = -c • m (K.bracket (σ f) h) := by
    intro f hf h hh
    rw [hDσ f hf, sl, hm, cl, hLm _ (K.ham_mem _), K.ham_apply hh, zero_sub, neg_smul]
  have h2 : ∀ f ∈ K.hol, ∀ h ∈ K.hol, ⁅⁅Dτ, m f⁆, m h⁆ = -c • m (K.bracket (τ f) h) := by
    intro f hf h hh
    rw [hDτ f hf, sl, hm, cl, hLm _ (K.ham_mem _), K.ham_apply hh, zero_sub, neg_smul]
  have h3 : ⁅⁅⁅Dσ, Dτ⁆, m φ⁆, m χ⁆ = ⁅Dσ, ⁅⁅Dτ, m φ⁆, m χ⁆⁆ - ⁅Dτ, ⁅⁅Dσ, m φ⁆, m χ⁆⁆ +
      ⁅⁅Dσ, m φ⁆, ⁅Dτ, m χ⁆⁆ - ⁅⁅Dτ, m φ⁆, ⁅Dσ, m χ⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h4 := congrArg L (lie_ham_sub_lie_ham hστ hσ hτ hσ_hol hτ_hol hφ hχ)
  have h5 := congrArg m (K.bracket_eq (σ φ) (τ χ))
  have h6 := congrArg m (K.bracket_eq (τ φ) (σ χ))
  rw [h3, h1 φ hφ χ hχ, h2 φ hφ χ hχ, lc, lc, hDσ _ (hτ_hol φ hφ χ hχ),
    hDτ _ (hσ_hol φ hφ χ hχ), hDσ φ hφ, hDσ χ hχ, hDτ φ hφ, hDτ χ hχ]
  simp only [sl, ls, cl, lc, hm, hLm _ (K.ham_mem _), hmL _ (K.ham_mem _),
    hL _ (K.ham_mem _) _ (K.ham_mem _)]
  have h7 : m (σ (K.bracket (τ φ) χ)) - m (τ (K.bracket (σ φ) χ)) =
      m (K.bracket (τ φ) (σ χ)) - m (K.bracket (σ φ) (τ χ)) := by
    rw [hσ, hτ, hστ, map_add, map_add]
    abel
  rw [map_sub, map_sub] at h4
  rw [map_sub] at h5 h6
  linear_combination (norm := module) (c ^ 2) • h4 + c • h5 - c • h6 - c • h7

end PolarisedBracket

end FurtherTheory.Faithful
