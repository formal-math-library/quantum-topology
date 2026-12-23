/-
The highest monomials of the composition factors of a tensor product of simple modules.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.RootProduct
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.QuantumGroup.QuantumAffineAlgorithm

/-!
# The highest monomials of composition factors

A simple module whose monomials occur in a module with a top monomial has for highest monomial the
top one times finitely many inverse factors `A_{i,a}⁻¹`, and the numbers of these factors at the
nodes are the coordinates of the difference of the highest weights.

## Main statements

* `GarsideBaxter.Transfer.exists_isHighestMonomial_sub_aProduct`.
* `GarsideBaxter.Transfer.exists_isHighestMonomial_factor`.
-/

open Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A simple module with monomials among those of a module with top monomial `top` has highest
monomial `top ∏ A_{i,a}^{-β(i,a)}` and the highest weight lower by `∑ β(i,a) α_i`. -/
theorem exists_isHighestMonomial_sub_aProduct (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {W S : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) S] {top : I × ℂˣ →₀ ℤ}
    (htop : HasTopMonomial C q (qCharacter C q W) top)
    (hS : ∀ m, (qCharacter C q S).coeff m ≠ 0 → (qCharacter C q W).coeff m ≠ 0) :
    ∃ β : I × ℂˣ →₀ ℕ,
      IsHighestMonomial C q S (monomialWeight (top - aProduct C q β)) (top - aProduct C q β) ∧
      ∀ j, monomialWeight top j - monomialWeight (top - aProduct C q β) j =
        ∑ i, C.cartan j i * (β.mapDomain Prod.fst i : ℤ) := by
  obtain ⟨m, -, -, -, -, -, hm⟩ := exists_highest_hasTopMonomial hC hq S
  obtain ⟨y, hy, rfl⟩ := htop.2 m (hS m (by rw [hm.1]; exact one_ne_zero))
  obtain ⟨β, rfl⟩ := exists_aProduct_of_mem_lowerCone hy
  rw [← sub_eq_add_neg] at hm
  refine ⟨β, isHighestMonomial_of_hasTopMonomial hC hq hm, fun j => ?_⟩
  rw [map_sub, Pi.sub_apply, sub_sub_cancel, monomialWeight_aProduct]

/-- A simple subquotient `R` of the quotient by `N` of a tensor product `W` of simples with highest
monomial `top` of weight `ω` has highest monomial `top ∏ A_{i,a}^{-β(i,a)}`, of weight `ω'`
with `ω - ω' = ∑ β(i,a) α_i`. -/
theorem exists_isHighestMonomial_factor (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top)
    (N : Submodule (QuantumAffine C q) W) (R : Submodule (QuantumAffine C q) (W.ofQuotient N))
    (hR : IsSimpleModule (QuantumAffine C q) R) :
    ∃ (β : I × ℂˣ →₀ ℕ) (ω' : I → ℤ),
      IsHighestMonomial C q ((W.ofQuotient N).ofSubmodule hq R) ω' (top - aProduct C q β) ∧
      ∀ j, ω j - ω' j = ∑ i, C.cartan j i * (β.mapDomain Prod.fst i : ℤ) := by
  have : IsSimpleModule (QuantumAffine C q) ((W.ofQuotient N).ofSubmodule hq R) := hR
  obtain ⟨htop, rfl⟩ := hasTopMonomial_of_isHighestMonomial hC hind hq hW h
  obtain ⟨β, hβ, hwt⟩ := exists_isHighestMonomial_sub_aProduct hC hq
    (S := (W.ofQuotient N).ofSubmodule hq R) htop
    fun m hm => coeff_qCharacter_ne_zero_of_subquotient hq W N R hm
  exact ⟨β, _, hβ, hwt⟩

end GarsideBaxter.Transfer
