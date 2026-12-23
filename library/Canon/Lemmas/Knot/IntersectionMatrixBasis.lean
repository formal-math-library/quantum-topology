/-
Sesquilinearity of the twisted pairing on twisted cocycles.
-/
import Canon.Lemmas.Knot.TwistedPairing

/-!
# Twisted cocycles and the twisted pairing

The twisted relative cocycles are a submodule over the Laurent polynomials, and the twisted
pairing is linear in the first and conjugate linear in the second argument.

## Main results

* `Knot.IsTwistedIntersectionMatrix.cocyclesModule`: the submodule of twisted relative cocycles.
* `Knot.IsTwistedIntersectionMatrix.twistedPairing_sum_left`,
  `Knot.IsTwistedIntersectionMatrix.twistedPairing_sum_right`: the pairing of linear combinations.
* `Knot.IsTwistedIntersectionMatrix.isHermitian`: an intersection matrix on a relative cycle is
  hermitian for the involution.
-/

open scoped LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace Knot

namespace IsTwistedIntersectionMatrix

variable {X : Type} [TopologicalSpace X] {m : ℕ} {S : Set X}
  {a : singularCochain X (ZMod m × ℤ) 1} {z : singularChain X 4}

variable (S a) in
/-- The twisted relative cocycles as a submodule over the Laurent polynomials. -/
def cocyclesModule : Submodule ℂ[T;T⁻¹] (singularCochain X ℂ[T;T⁻¹] 2) where
  carrier := twistedCocycles S a
  add_mem' {φ ψ} hφ hψ := ⟨add_mem hφ.1 hψ.1, by
    have h1 := hφ.2; have h2 := hψ.2
    funext σ
    have := congrArg₂ (· + ·) (congrFun h1 σ) (congrFun h2 σ)
    simp only [twistedCoboundary, Pi.add_apply, Pi.zero_apply, add_zero] at this ⊢
    rw [← this]
    simp only [smul_add, Finset.sum_add_distrib, mul_add]
    abel⟩
  zero_mem' := ⟨zero_mem _, by funext σ; simp [twistedCoboundary]⟩
  smul_mem' c φ hφ := ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
      simp [mem_relativeCochains_iff_forall.1 hφ.1 σ hσ], by
    funext σ
    have := congrArg (c * ·) (congrFun hφ.2 σ)
    simp only [twistedCoboundary, Pi.smul_apply, Pi.zero_apply, mul_zero, smul_eq_mul] at this ⊢
    rw [← this, mul_add, Finset.mul_sum]
    simp only [mul_smul_comm]
    ring⟩

/-- The pairing is linear in the first argument. -/
theorem twistedPairing_sum_left {ι : Type*} (s : Finset ι) (b : ι → ℂ[T;T⁻¹])
    (φ : ι → singularCochain X ℂ[T;T⁻¹] 2) (ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z (∑ i ∈ s, b i • φ i) ψ = ∑ i ∈ s, b i * twistedPairing a z (φ i) ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.smul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

/-- The pairing is conjugate linear in the second argument. -/
theorem twistedPairing_sum_right {ι : Type*} (s : Finset ι) (b : ι → ℂ[T;T⁻¹])
    (φ : singularCochain X ℂ[T;T⁻¹] 2) (ψ : ι → singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z φ (∑ i ∈ s, b i • ψ i) =
      ∑ i ∈ s, conjugate (b i) * twistedPairing a z φ (ψ i) := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← conjugateHom_apply, map_sum, map_mul,
    Finset.smul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}

/-- A twisted intersection matrix on a relative cycle is hermitian for the involution. -/
theorem isHermitian (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    (h : IsBasisMatrix S a z A) (i j : Fin k) : conjugate (A j i) = A i j := by
  obtain ⟨-, ha, φ, hφ, hA, -, -⟩ := h
  rw [hA, hA, conjugate_twistedPairing ha hz (hφ i).1 (hφ i).2 (hφ j).2]

end IsTwistedIntersectionMatrix

end Knot
