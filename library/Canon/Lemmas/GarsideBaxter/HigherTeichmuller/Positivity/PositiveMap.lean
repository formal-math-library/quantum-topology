/-
The map behind a positive representation.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# Equivariant positive maps

The positivity of a homomorphism to `PGL_m(ℝ)` is studied relative to one fixed homomorphism `ρ₀`
to `PSL₂(ℝ)`, the holonomy of a hyperbolic structure of a closed surface.  A homomorphism is
positive relative to `ρ₀` when it has an equivariant positive map of the endpoints to flags; proofs
pass between the two through the equivalence below.

## Main definitions and statements

* `IsPositiveRep`: positivity relative to `ρ₀`.
* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf`: an equivariant positive map.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff`: the positive representations are those with
  such a map.
-/

open Matrix FockGoncharov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- The homomorphism `ρ` is **positive relative to** `ρ₀`: an equivariant map of the endpoints of
`ρ₀` to flags sends cyclically ordered tuples, in either sense of the circle, to positive tuples.
For the holonomy `ρ₀` of a closed hyperbolic surface these are the positive representations
`FockGoncharov.IsPositiveRep`. -/
def _root_.IsPositiveRep (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m) : Prop :=
  ∃ Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m,
    (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
    ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n → (∀ i, x i ∈ geodesicEndpoints ρ₀) →
      IsCyclicallyOrdered x → IsPositiveTuple (Ψ ∘ x)

/-- An equivariant map of the endpoints of `ρ₀` to flags, for `ρ`, that is positive on the tuples
in positive order. -/
def IsPositiveMapOf (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m)
    (Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m) : Prop :=
  (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
    (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
  ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n → (∀ i, x i ∈ geodesicEndpoints ρ₀) →
    IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x)

/-- A representation is positive when it has an equivariant map that is positive on the tuples in
positive order: the tuples in the opposite order go to reversed positive tuples. -/
theorem isPositiveRep_iff {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m} :
    IsPositiveRep ρ₀ ρ ↔ ∃ Ψ, IsPositiveMapOf ρ₀ ρ Ψ := by
  refine exists_congr fun Ψ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h n x hn hx hord => h n x hn hx (.inl hord)
  · rintro h n x hn hx (hord | hord)
    · exact h n x hn hx hord
    · simpa [Function.comp_def] using
        IsPositiveTuple.reverse (h n (x ∘ Fin.rev) hn (fun i => hx _) hord)

end GarsideBaxter.HigherTeichmuller
