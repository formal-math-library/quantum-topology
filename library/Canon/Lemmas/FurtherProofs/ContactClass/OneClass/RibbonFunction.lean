/-
Functions that measure the distance from loops in a page.
-/
import Canon.Manifold3.Contact

/-!
# Functions about loops in a page

The thin ribbons about loops in a page are the parts where a function is small that vanishes on the
loops and has no critical points near them.

## Main definitions

* `FurtherProofs.ContactClass.IsRibbonFunction π P F Γ V ε ρ f`: the function `f` on the open set
  `V` about the loops `Γ` in the page `P`.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- On the open set `V` the function `f` measures how far a point of the page `P` is from the loops
`Γ`: it vanishes on them only, it is smooth without critical points where it is positive and small,
and it is the distance from the middle line in a square of the strips `F i`. -/
structure IsRibbonFunction {M κ : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (π : M → ℂ) (P : Set M) (F : κ → ℝ × ℝ → M)
    (Γ V : Set M) (ε ρ : ℝ) (f : M → ℝ) : Prop where
  isOpen : IsOpen V
  subset : Γ ⊆ V
  continuousOn : ContinuousOn f V
  nonneg : ∀ x ∈ V, 0 ≤ f x
  eq_zero_iff : ∀ x ∈ V ∩ P, f x = 0 ↔ x ∈ Γ
  isCompact : IsCompact {x ∈ V ∩ P | f x ≤ ε}
  contMDiffAt : ∀ x ∈ V, 0 < f x → f x < ε → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x
  exists_ne_zero : ∀ x ∈ V ∩ P, 0 < f x → f x < ε → ∃ v : TangentSpace (𝓡 3) x,
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ 0
  apply_square : ∀ i, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ,
    F i p ∈ V ∩ P ∧ f (F i p) = |p.1 - 1 / 2|

end FurtherProofs.ContactClass
