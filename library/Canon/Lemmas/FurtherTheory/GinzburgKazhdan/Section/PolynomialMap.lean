/-
Polynomial maps between vector spaces.
-/
import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Polynomial maps

A map from a vector space to a finite-dimensional one is polynomial when its composites with
linear forms are polynomial functions.  Such maps compose, are closed under bilinear operations
and pull polynomial functions back to polynomial functions.

## Main definitions

* `FurtherTheory.KostantSection.IsPolynomialMap τ`: the map `τ` is polynomial.

## Main results

* `FurtherTheory.KostantSection.IsPolynomialMap.comp_mem`: pull-back of polynomial functions.
* `FurtherTheory.KostantSection.IsPolynomialMap.bilinear`: closure under bilinear operations.
-/

open Module

namespace FurtherTheory.KostantSection

variable {k V W U T : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] [AddCommGroup T] [Module k T]

variable (k) in
/-- A map between vector spaces is polynomial when its composites with linear forms are
polynomial functions. -/
def IsPolynomialMap (τ : V → W) : Prop :=
  ∀ l : Dual k W, (fun v ↦ l (τ v)) ∈ polynomialFunctions k V

/-- A linear map is polynomial. -/
theorem isPolynomialMap_linear (τ : V →ₗ[k] W) : IsPolynomialMap k τ := fun l ↦
  Algebra.subset_adjoin ⟨l ∘ₗ τ, rfl⟩

/-- The identity is polynomial. -/
theorem isPolynomialMap_id : IsPolynomialMap k fun v : V ↦ v :=
  isPolynomialMap_linear LinearMap.id

/-- A constant map is polynomial. -/
theorem isPolynomialMap_const (w : W) : IsPolynomialMap k fun _ : V ↦ w := fun l ↦
  algebraMap_mem (polynomialFunctions k V) (l w)

namespace IsPolynomialMap

variable {τ τ' : V → W}

/-- Pull-back along a polynomial map keeps polynomial functions. -/
theorem comp_mem (hτ : IsPolynomialMap k τ) {φ : W → k} (hφ : φ ∈ polynomialFunctions k W) :
    (fun v ↦ φ (τ v)) ∈ polynomialFunctions k V := by
  induction hφ using Algebra.adjoin_induction with
  | mem φ hφ =>
    obtain ⟨l, rfl⟩ := hφ
    exact hτ l
  | algebraMap r => exact algebraMap_mem (polynomialFunctions k V) r
  | add φ ψ _ _ hφ hψ => exact add_mem hφ hψ
  | mul φ ψ _ _ hφ hψ => exact mul_mem hφ hψ

/-- Polynomial maps compose. -/
theorem comp {σ : W → U} (hσ : IsPolynomialMap k σ) (hτ : IsPolynomialMap k τ) :
    IsPolynomialMap k fun v ↦ σ (τ v) := fun l ↦ hτ.comp_mem (hσ l)

/-- Sums of polynomial maps are polynomial. -/
theorem add (hτ : IsPolynomialMap k τ) (hτ' : IsPolynomialMap k τ') :
    IsPolynomialMap k fun v ↦ τ v + τ' v := fun l ↦ by
  simp only [map_add]
  exact add_mem (hτ l) (hτ' l)

/-- Differences of polynomial maps are polynomial. -/
theorem sub (hτ : IsPolynomialMap k τ) (hτ' : IsPolynomialMap k τ') :
    IsPolynomialMap k fun v ↦ τ v - τ' v := fun l ↦ by
  simp only [map_sub]
  exact sub_mem (hτ l) (hτ' l)

/-- Multiples of polynomial maps are polynomial. -/
theorem smul (c : k) (hτ : IsPolynomialMap k τ) : IsPolynomialMap k fun v ↦ c • τ v := fun l ↦ by
  simp only [map_smul]
  exact (polynomialFunctions k V).smul_mem (hτ l) c

/-- Finite sums of polynomial maps are polynomial. -/
theorem sum {ι : Type*} (s : Finset ι) {τ : ι → V → W} (hτ : ∀ i ∈ s, IsPolynomialMap k (τ i)) :
    IsPolynomialMap k fun v ↦ ∑ i ∈ s, τ i v := fun l ↦ by
  simp only [map_sum]
  have h := sum_mem (S := polynomialFunctions k V) fun i hi ↦ hτ i hi l
  convert h using 1
  ext v
  simp

/-- A bilinear operation on polynomial maps gives a polynomial map. -/
theorem bilinear [FiniteDimensional k W] (B : W →ₗ[k] U →ₗ[k] T) (hτ : IsPolynomialMap k τ)
    {σ : V → U} (hσ : IsPolynomialMap k σ) : IsPolynomialMap k fun v ↦ B (τ v) (σ v) := fun l ↦ by
  let b := Module.finBasis k W
  have h := sum_mem (S := polynomialFunctions k V) (t := Finset.univ) fun i _ ↦
    mul_mem (hτ (b.coord i)) (hσ (l ∘ₗ B (b i)))
  convert h using 1
  ext v
  beta_reduce
  conv_lhs => rw [← b.sum_repr (τ v)]
  rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end IsPolynomialMap

/-- The polynomial functions on a finite-dimensional space over an infinite field have no zero
divisors. -/
theorem eq_zero_of_mul_eq_zero [Infinite k] [FiniteDimensional k V] {f g : V → k}
    (hf : f ∈ polynomialFunctions k V) (hg : g ∈ polynomialFunctions k V)
    (hfg : ∀ v, f v * g v = 0) {w : V} (hw : g w ≠ 0) (v : V) : f v = 0 := by
  let b := Module.finBasis k V
  obtain ⟨F, rfl⟩ := b.exists_polynomialFunctionHom_eq hf
  obtain ⟨G, rfl⟩ := b.exists_polynomialFunctionHom_eq hg
  have h0 : F * G = 0 := b.polynomialFunctionHom_injective (by
    rw [map_mul, map_zero]
    exact funext hfg)
  rcases mul_eq_zero.1 h0 with rfl | rfl
  · rw [map_zero, Pi.zero_apply]
  · rw [map_zero, Pi.zero_apply] at hw
    exact absurd rfl hw

end FurtherTheory.KostantSection
