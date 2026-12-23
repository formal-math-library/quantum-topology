/-
Scalar 6j-symbols with the three identities of the moves.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card

/-!
# Systems of scalar 6j-symbols

With a base chosen in every multiplicity space the modified 6j-symbols become scalars. The six
labels of a tetrahedron with vertices in the order `0 < 1 < 2 < 3` are listed as
`i = 01`, `j = 12`, `e = 02`, `l = 23`, `m = 03`, `n = 13`, each edge being directed from its
higher end to its lower one, and the four indices as those of the faces `023`, `012`, `123`,
`013`. A face `abc` has `mult (ac) (ab) (bc)` indices. The sign says whether the order of the
vertices is positive.

## Main definitions

* `SpineCalculus.SymbolSystem`: scalar 6j-symbols satisfying the five-term identity, the
  orthonormality relation and the fusion law of the weights.
-/

namespace SpineCalculus

universe w₁ w v

/-- Scalar 6j-symbols for labels `Λ` graded by `G`, with values in `k`, that satisfy the three
identities of the moves when all degrees avoid `X`. -/
structure SymbolSystem (G : Type w₁) [AddCommGroup G] (X : Set G) (k : Type w) [Field k]
    (Λ : Type v) [DecidableEq Λ] where
  /-- The labels of a degree. -/
  label : G → Finset Λ
  /-- The weight of an edge off the link. -/
  dim : Λ → k
  /-- The weight of an edge of the link. -/
  weight : Λ → k
  /-- The number of indices of a face `abc`, by the labels of `ac`, `ab`, `bc`. -/
  mult : Λ → Λ → Λ → ℕ
  /-- The symbol of a tetrahedron. -/
  sixJ : (pos : Bool) → (i j e l m n : Λ) → (f₀₂₃ f₀₁₂ f₁₂₃ f₀₁₃ : ℕ) → k
  /-- The labels of generic degree have non-zero weight `dim`. -/
  dim_ne_zero : ∀ g, g ∉ X → ∀ x ∈ label g, dim x ≠ 0
  /-- The five-term identity: vertices `0 < 1 < 2 < 3 < 4`, the tetrahedra `0234`, `0124` against
  `0123`, `0134`, `1234` around the edge `13`, all positive. -/
  five_term : ∀ g₁ g₂ g₃ g₄ : G, g₁ ∉ X → g₂ ∉ X → g₃ ∉ X → g₄ ∉ X → g₁ + g₂ ∉ X →
    g₂ + g₃ ∉ X → g₃ + g₄ ∉ X → g₁ + g₂ + g₃ ∉ X → g₂ + g₃ + g₄ ∉ X →
    g₁ + g₂ + g₃ + g₄ ∉ X →
    ∀ a ∈ label g₁, ∀ b ∈ label g₂, ∀ c ∈ label g₃, ∀ e ∈ label g₄, ∀ q ∈ label (g₁ + g₂),
    ∀ p ∈ label (g₁ + g₂ + g₃), ∀ m ∈ label (g₁ + g₂ + g₃ + g₄), ∀ s ∈ label (g₃ + g₄),
    ∀ t ∈ label (g₂ + g₃ + g₄),
    ∀ u₁ < mult m p e, ∀ u₂ < mult p q c, ∀ u₃ < mult q a b, ∀ v₃ < mult s c e,
    ∀ v₂ < mult t b s, ∀ v₁ < mult m a t,
      ∑ r ∈ Finset.range (mult m q s),
          sixJ true q c p e m s u₁ u₂ v₃ r * sixJ true a b q s m t r u₃ v₂ v₁ =
        ∑ x ∈ label (g₂ + g₃), dim x * ∑ r ∈ Finset.range (mult x b c),
          ∑ y ∈ Finset.range (mult p a x), ∑ z ∈ Finset.range (mult t x e),
            sixJ true a b q c p x u₂ u₃ r y * sixJ true a x p e m t u₁ y z v₁ *
              sixJ true b c x e t s z r v₃ v₂
  /-- The orthonormality relation: two tetrahedra `0123` of opposite signs glued along `123` and
  `013`, summed over the edge `13`; their edges `02` may differ. -/
  orthonormality : ∀ g₁ g₂ g₃ : G, g₁ ∉ X → g₂ ∉ X → g₃ ∉ X → g₁ + g₂ ∉ X → g₂ + g₃ ∉ X →
    g₁ + g₂ + g₃ ∉ X →
    ∀ i ∈ label g₁, ∀ j ∈ label g₂, ∀ l ∈ label g₃, ∀ e ∈ label (g₁ + g₂),
    ∀ e' ∈ label (g₁ + g₂), ∀ m ∈ label (g₁ + g₂ + g₃),
    ∀ a₁ < mult m e l, ∀ a₂ < mult e i j, ∀ b₁ < mult m e' l, ∀ b₂ < mult e' i j,
      ∑ n ∈ label (g₂ + g₃), dim n * ∑ r ∈ Finset.range (mult n j l),
          ∑ s ∈ Finset.range (mult m i n),
            sixJ true i j e l m n a₁ a₂ r s * sixJ false i j e' l m n b₁ b₂ r s =
        if e = e' ∧ a₁ = b₁ ∧ a₂ = b₂ then (dim e)⁻¹ else 0
  /-- The fusion law of the weights. -/
  fusion : ∀ g g' : G, g ∉ X → g' ∉ X → g + g' ∉ X → ∀ e ∈ label g,
    ∑ l ∈ label g', ∑ m ∈ label (g + g'), weight l * weight m * (mult m e l : k) = weight e

end SpineCalculus
