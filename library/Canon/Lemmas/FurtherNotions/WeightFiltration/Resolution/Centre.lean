/-
Centres of weighted blow-ups.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Centres of weighted blow-ups

A weighted set of functions on a smooth variety, such as the equations of a subvariety with the
weight `1`, has near a point where it is most singular one centre, a list of coordinates
`y₁, …, y_k` with weights `w₁ ≥ … ≥ w_k > 0`.  It is found by taking derivatives.

## Main definitions

* `FurtherNotions.WeightFiltration.derived P w E`: the derivatives of the members of `E` along
  derivations that kill `P`, each derivative costing the weight `w`.
* `FurtherNotions.WeightFiltration.weightIdeal l c`: the functions of weight at least `c` for the
  functions and weights of the list `l`.
* `FurtherNotions.WeightFiltration.IsChain P E l`: the members of `l` are successive derivatives of `E`.
* `FurtherNotions.WeightFiltration.IsCentre P E l`: the list `l` is a centre of `E`.
-/

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The derivatives of the members of `E` along derivations that kill the members of `P`, each
derivative costing the weight `w`, as long as the weight stays positive. -/
inductive derived (P : List A) (w : ℚ) (E : Set (ℚ × A)) : ℚ → A → Prop
  | of {c : ℚ} {g : A} : (c, g) ∈ E → derived P w E c g
  | deriv {c : ℚ} {g : A} (D : Derivation ℚ A A) : (∀ y ∈ P, D y = 0) → w < c →
      derived P w E c g → derived P w E (c - w) (D g)

/-- The ideal of the functions whose weight is at least `c`, when the functions of the list `l`
have the given weights: it is spanned by the monomials of weight at least `c`. -/
def weightIdeal : List (A × ℚ) → ℚ → Ideal A
  | [], c => if c ≤ 0 then ⊤ else ⊥
  | p :: l, c => ⨆ j : ℕ, Ideal.span {p.1 ^ j} * weightIdeal l (c - j * p.2)

/-- The list `l` of functions and weights is a **chain** of the weighted set `E` over the functions
`P`: the first function `y`, of weight `w`, is a derivative of weight `w` of a member of `E` and a
coordinate over `P`, the further weights are at most `w`, and the rest of the list is a chain of the
derivatives over `y` and `P`. -/
inductive IsChain : List A → Set (ℚ × A) → List (A × ℚ) → Prop
  | nil {P : List A} {E : Set (ℚ × A)} : IsChain P E []
  | cons {P : List A} {E : Set (ℚ × A)} {y : A} {w : ℚ} {l : List (A × ℚ)} : 0 < w →
      derived P w E w y → (∃ D : Derivation ℚ A A, (∀ z ∈ P, D z = 0) ∧ D y = 1) →
      (∀ q ∈ l, q.2 ≤ w) → IsChain (y :: P) {p | derived P w E p.1 p.2} l →
      IsChain P E ((y, w) :: l)

/-- The list `l` of functions and weights is a **centre** of the weighted set `E` over the functions
`P`: a chain that cannot be continued, since the last derivatives vanish where `P` and the members
of `l` do. -/
inductive IsCentre : List A → Set (ℚ × A) → List (A × ℚ) → Prop
  | nil {P : List A} {E : Set (ℚ × A)} : (∀ p ∈ E, p.2 ∈ Ideal.span {y | y ∈ P}) → IsCentre P E []
  | cons {P : List A} {E : Set (ℚ × A)} {y : A} {w : ℚ} {l : List (A × ℚ)} : 0 < w →
      derived P w E w y → (∃ D : Derivation ℚ A A, (∀ z ∈ P, D z = 0) ∧ D y = 1) →
      (∀ q ∈ l, q.2 ≤ w) → IsCentre (y :: P) {p | derived P w E p.1 p.2} l →
      IsCentre P E ((y, w) :: l)

/-- A centre is a chain. -/
theorem IsCentre.isChain {P : List A} {E : Set (ℚ × A)} {l : List (A × ℚ)} (h : IsCentre P E l) :
    IsChain P E l := by
  induction h with
  | nil _ => exact .nil
  | cons hw hy hD hl _ ih => exact .cons hw hy hD hl ih

end FurtherNotions.WeightFiltration
