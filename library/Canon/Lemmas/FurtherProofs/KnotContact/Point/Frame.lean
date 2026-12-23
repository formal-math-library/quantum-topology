/-
Vectors and covectors in a ring with a left and a right module, moved by braids.
-/
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Frames

A knot has a ring of cords, the left module of the cords to the knot from a point, and the right
module of the cords back.  For the closure of a braid the cords that run straight from the point to
the strands and back are a frame: covectors `v i` and vectors `u i` with `v i · u i = 1 - m`.  The
operator `x i = 1 - u i v i` is the loop round the strand `i`.  A letter of the braid moves the
frame, and after all letters each strand is back up to a class of the torus.

## Main definitions

* `KnotContact.Cord.IsPairing μ`: products of the modules with values in the ring.
* `KnotContact.Cord.moveLetter`, `KnotContact.Cord.moveWord`: frames moved by braids.
* `KnotContact.Cord.IsClosedFrame τ μ w γ F`: the word `w` moves the frame `F` to itself up to the
  classes `γ`.
* `KnotContact.Cord.IsUniversalFrame τ μ w γ F`: all relations come from this one.
-/

open Multiplicative MulOpposite

namespace KnotContact.Cord

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]

/-- A product of a left and of a right module with values in the ring, linear on both sides. -/
structure IsPairing (μ : M →+ N →+ R) : Prop where
  smul_left : ∀ (r : R) (x : M) (y : N), μ (r • x) y = r * μ x y
  smul_right : ∀ (r : R) (x : M) (y : N), μ x (op r • y) = μ x y * r

variable (τ : Multiplicative (ℤ × ℤ) →* R) (μ : M →+ N →+ R) {n : ℕ}

/-- The frame after a letter: the strand of the slot `i + 1` comes to the slot `i` and passes behind
the other one, or the strand of the slot `i` to the slot `i + 1`, for the inverse letter. -/
def moveLetter (a : Fin (n - 1) × Bool) (F : (Fin n → M) × (Fin n → N)) :
    (Fin n → M) × (Fin n → N) :=
  let i : Fin n := ⟨a.1, by omega⟩
  let j : Fin n := ⟨a.1 + 1, by omega⟩
  let m := τ (ofAdd (0, -1))
  bif a.2 then
    (Function.update (Function.update F.1 j (F.1 i)) i
        (F.1 j + (μ (F.1 j) (F.2 i) * m) • F.1 i),
      Function.update (Function.update F.2 j (F.2 i)) i
        (F.2 j - op (μ (F.1 i) (F.2 j)) • F.2 i))
  else
    (Function.update (Function.update F.1 i (F.1 j)) j
        (F.1 i - μ (F.1 i) (F.2 j) • F.1 j),
      Function.update (Function.update F.2 i (F.2 j)) j
        (F.2 i + op (m * μ (F.1 j) (F.2 i)) • F.2 j))

/-- The frame after a word, the last letter first. -/
def moveWord (w : List (Fin (n - 1) × Bool)) (F : (Fin n → M) × (Fin n → N)) :
    (Fin n → M) × (Fin n → N) :=
  w.foldr (moveLetter τ μ) F

/-- Covectors and vectors with the products `1 - m`, which the word `w` moves to themselves up to
the classes `γ`. -/
structure IsClosedFrame (w : List (Fin (n - 1) × Bool)) (γ : Fin n → Multiplicative (ℤ × ℤ))
    (F : (Fin n → M) × (Fin n → N)) : Prop extends IsPairing μ where
  self : ∀ i, μ (F.1 i) (F.2 i) = 1 - τ (ofAdd (0, 1))
  left : ∀ i, (moveWord τ μ w F).1 i = τ (γ i) • F.1 i
  right : ∀ i, (moveWord τ μ w F).2 i = op (τ (γ i)⁻¹) • F.2 i

/-- A closed frame that generates the ring and the modules, and whose relations hold in every other
one. -/
structure IsUniversalFrame (w : List (Fin (n - 1) × Bool)) (γ : Fin n → Multiplicative (ℤ × ℤ))
    (F : (Fin n → M) × (Fin n → N)) : Prop extends IsClosedFrame τ μ w γ F where
  span_left : Submodule.span R (Set.range F.1) = ⊤
  span_right : Submodule.span Rᵐᵒᵖ (Set.range F.2) = ⊤
  closure_eq_top : Subring.closure (Set.range τ ∪ Set.range fun i : Fin n × Fin n =>
    μ (F.1 i.1) (F.2 i.2)) = ⊤
  exists_hom : ∀ {R' M' N' : Type} [Ring R'] [AddCommGroup M'] [Module R' M'] [AddCommGroup N']
    [Module R'ᵐᵒᵖ N'] {τ' : Multiplicative (ℤ × ℤ) →* R'} {μ' : M' →+ N' →+ R'}
    {F' : (Fin n → M') × (Fin n → N')}, IsClosedFrame τ' μ' w γ F' →
    ∃ (f : R →+* R') (g : M →+ M') (h : N →+ N'), (∀ r x, g (r • x) = f r • g x) ∧
      (∀ r y, h (op r • y) = op (f r) • h y) ∧ (∀ x y, f (μ x y) = μ' (g x) (h y)) ∧
      (∀ c, f (τ c) = τ' c) ∧ (∀ i, g (F.1 i) = F'.1 i) ∧ ∀ i, h (F.2 i) = F'.2 i

end KnotContact.Cord
