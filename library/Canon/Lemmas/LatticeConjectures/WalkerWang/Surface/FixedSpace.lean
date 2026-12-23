import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Trace

/-!
# The fixed space of a monomial representation of a finite group

A finite abelian group `K` acts on a finite-dimensional space by an operator `U k` for each `k`,
with `U j * U k = U (j + k)`, where `U 0` may be a projection other than the identity. The
dimension of the common fixed space is the average of the traces. When each `U k` carries the
standard basis vectors to multiples of standard basis vectors, its `LinearMap.trace` is the sum of
the phases at the fixed labels.

## Main results

* `LatticeConjectures.MonomialRep.card_mul_finrank_fixedSpace`: the dimension as an average.
* `LatticeConjectures.MonomialRep.trace_eq_sum`: `LinearMap.trace` of a monomial operator.
* `LatticeConjectures.MonomialRep.card_mul_finrank_eq_sum`: the two together.
* `LatticeConjectures.MonomialRep.forall_fixed_of_single_averages`: a vector fixed by the average
  over each factor of a product of groups is fixed by the whole product.
* `LatticeConjectures.MonomialRep.sum_eq_of_addChar`: a sum of phases that vary by a character.
-/

namespace LatticeConjectures.MonomialRep

open LinearMap

section Average

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {K : Type*} [AddCommGroup K]
  (U : K → W →ₗ[ℂ] W)

/-- The vectors that every operator of a family fixes. -/
abbrev fixedSpace : Submodule ℂ W := ⨅ k, LinearMap.ker (U k - 1)

omit [AddCommGroup K] in
/-- A vector is in the fixed space exactly when every operator fixes it. -/
theorem mem_fixedSpace {w : W} : w ∈ fixedSpace U ↔ ∀ k, U k w = w := by
  simp [fixedSpace, LinearMap.mem_ker, sub_eq_zero]

variable [Fintype K]

/-- The average of a representation of a finite group is a projection onto its fixed vectors. -/
theorem isProj_average (hmul : ∀ j k, U j ∘ₗ U k = U (j + k)) :
    LinearMap.IsProj (fixedSpace U) ((Fintype.card K : ℂ)⁻¹ • ∑ k, U k) := by
  have hne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · rw [mem_fixedSpace]
    intro j
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun k => ?_
    exact LinearMap.congr_fun (hmul j k) w
  · rw [mem_fixedSpace] at hw
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, hw, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The order of the group times the dimension of the fixed vectors is the sum of the traces. -/
theorem card_mul_finrank_fixedSpace [FiniteDimensional ℂ W]
    (hmul : ∀ j k, U j ∘ₗ U k = U (j + k)) :
    (Fintype.card K : ℂ) * Module.finrank ℂ (fixedSpace U) = ∑ k, LinearMap.trace ℂ W (U k) := by
  have hne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← (isProj_average U hmul).trace, map_smul, map_sum, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

end Average

section Factors

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {P : Type*} [Fintype P] [DecidableEq P]
  {G : Type*} [AddCommGroup G] [Fintype G] (U : (P → G) → W →ₗ[ℂ] W)

/-- In a representation of `P → G`, a vector that the neutral element fixes and that the average
over each factor fixes is fixed by every element. -/
theorem forall_fixed_of_single_averages (hmul : ∀ j k, U j ∘ₗ U k = U (j + k)) {w : W}
    (h₀ : U 0 w = w)
    (h : ∀ p, (Fintype.card G : ℂ)⁻¹ • ∑ s, U (Pi.single p s) w = w) (k : P → G) : U k w = w := by
  have hs : ∀ p t, U (Pi.single p t) w = w := fun p t => by
    conv_lhs => rw [← h p]
    conv_rhs => rw [← h p]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun s => ?_
    rw [← LinearMap.comp_apply, hmul, ← Pi.single_add, Equiv.coe_addLeft]
  rw [← Finset.univ_sum_single k]
  refine Finset.sum_induction _ (fun x => U x w = w) (fun a b ha hb => ?_) h₀ fun p _ => hs p _
  rw [← hmul, LinearMap.comp_apply, hb, ha]

end Factors

section Monomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `LinearMap.trace` of an operator that sends each standard basis vector to a multiple of one:
the sum of the multipliers at the fixed labels. -/
theorem trace_eq_sum (U : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (t : ι → ι) (χ : ι → ℂ)
    (h : ∀ i, U (EuclideanSpace.single i 1) = χ i • EuclideanSpace.single (t i) 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ ι) U = ∑ i, if t i = i then χ i else 0 := by
  rw [trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, h, eq_comm]

/-- The order of the group times the dimension of the fixed space of a monomial representation is
the sum of the multipliers over the pairs of an element and a label fixed by it. -/
theorem card_mul_finrank_eq_sum {K : Type*} [AddCommGroup K] [Fintype K]
    (U : K → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (t : K → ι → ι) (χ : K → ι → ℂ)
    (hmul : ∀ j k, U j ∘ₗ U k = U (j + k))
    (h : ∀ k i, U k (EuclideanSpace.single i 1) = χ k i • EuclideanSpace.single (t k i) 1) :
    (Fintype.card K : ℂ) * Module.finrank ℂ (fixedSpace U) =
      ∑ k, ∑ i, if t k i = i then χ k i else 0 := by
  rw [card_mul_finrank_fixedSpace U hmul]
  exact Finset.sum_congr rfl fun k _ => trace_eq_sum _ _ _ (h k)

end Monomial

section Character

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- A sum of phases that change by a character under translation is the number of terms times
the phase at the origin if the character is trivial, and vanishes otherwise. -/
theorem sum_eq_of_addChar (f : A → ℂ) (ψ : AddChar A ℂ) (h : ∀ a, f a = f 0 * ψ a)
    [Decidable (ψ = 0)] : ∑ a, f a = if ψ = 0 then Fintype.card A * f 0 else 0 := by
  rw [Fintype.sum_congr _ _ h, ← Finset.mul_sum, AddChar.sum_eq_ite, mul_ite, mul_zero, mul_comm]

end Character

end LatticeConjectures.MonomialRep
