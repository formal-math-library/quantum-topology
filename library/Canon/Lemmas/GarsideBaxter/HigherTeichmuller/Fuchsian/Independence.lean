/-
Positive representations do not depend on the hyperbolic structure.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# Positivity and the choice of the hyperbolic structure

Let a map of the lines carry the attracting point of every element for one hyperbolic structure to
that for another one, keeping or reversing the cyclic order of the endpoints.  Then a positive
representation for the second structure is one for the first, since positive tuples read
backwards are positive.

## Main statement

* `GarsideBaxter.HigherTeichmuller.isPositiveRep_of_boundaryMap`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)}

/-- A map that carries attracting points to attracting points is equivariant on the endpoints. -/
theorem equivariant_of_isAttracting {k : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)}
    (hk : ∀ γ x, IsAttracting ρ₁ γ x → IsAttracting ρ₀ γ (k x)) {δ : Γ} {N M : SL(2, ℝ)}
    (hN : (N : PSL(2, ℝ)) = ρ₁ δ) (hM : (M : PSL(2, ℝ)) = ρ₀ δ) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : x ∈ geodesicEndpoints ρ₁) : k (N • x) = M • k x := by
  obtain ⟨γ, -, hγ⟩ : ∃ γ, γ ≠ 1 ∧ IsAttracting ρ₁ γ x := hx
  exact (hk _ _ (hγ.conj hN)).unique ((hk _ _ hγ).conj hM)

/-- **Independence of the hyperbolic structure.** -/
theorem isPositiveRep_of_boundaryMap {k : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)}
    (hk : ∀ γ x, IsAttracting ρ₁ γ x → IsAttracting ρ₀ γ (k x))
    (horder : (∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), (∀ i, x i ∈ geodesicEndpoints ρ₁) →
        IsInPositiveOrder x → IsInPositiveOrder fun i => k (x i)) ∨
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), (∀ i, x i ∈ geodesicEndpoints ρ₁) →
        IsInPositiveOrder x → IsInPositiveOrder fun i => k (x i.rev))
    {ρ : Γ →* RealPGL m} (hρ : IsPositiveRep ρ₀ ρ) : IsPositiveRep ρ₁ ρ := by
  obtain ⟨Ψ, hequiv, hpos⟩ := isPositiveRep_iff.1 hρ
  have hmem : ∀ x ∈ geodesicEndpoints ρ₁, k x ∈ geodesicEndpoints ρ₀ := by
    intro x hx
    obtain ⟨γ, hγ, hx⟩ : ∃ γ, γ ≠ 1 ∧ IsAttracting ρ₁ γ x := hx
    exact ⟨γ, hγ, hk _ _ hx⟩
  refine isPositiveRep_iff.2 ⟨Ψ ∘ k, fun δ N A hN hA x hx => ?_, fun n x hn hxE hx => ?_⟩
  · obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ δ)
    rw [Function.comp_apply, equivariant_of_isAttracting hk hN hM hx]
    exact hequiv δ M A hM hA _ (hmem x hx)
  · rcases horder with ho | ho
    · exact hpos n (k ∘ x) hn (fun i => hmem _ (hxE i)) (ho n x hxE hx)
    · have h := IsPositiveTuple.reverse
        (hpos n (fun i => k (x i.rev)) hn (fun i => hmem _ (hxE _)) (ho n x hxE hx))
      simpa [Function.comp_def] using h

end GarsideBaxter.HigherTeichmuller
