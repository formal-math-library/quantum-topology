/-
Categories whose simple objects are labelled by weights of an orthogonal Lie algebra.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Labellings by weights of the orthogonal Lie algebras

The weights are written in the coordinates `ε i`, in which those of the vector representation are
`± ε i` and, for `𝔰𝔬_{2n+1}`, also `0`.

* `TubaWenzl.IsVectorLabelling`: the simple objects are labelled by a set of weights, and tensoring
  with the generator adds a weight of the vector representation.
* `TubaWenzl.weightsD`, `TubaWenzl.weightsB`: the sets of weights in an alcove.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TubaWenzl

/-- The simple objects are labelled by the weights in `S`, and tensoring with `X` adds a weight of
the vector representation of an orthogonal Lie algebra of rank `n`: `± ε i`, and `0` at the weights
in `loop`. -/
structure IsVectorLabelling {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] {n : ℕ} (S loop : Set (Fin n → ℤ)) (L : (Fin n → ℤ) → C) (X : C) :
    Prop where
  /-- The weight `0` is a label. -/
  zero_mem : 0 ∈ S
  /-- It labels the unit object. -/
  unit : Nonempty (𝟙_ C ≅ L 0)
  /-- The labelled objects are simple. -/
  simple : ∀ x ∈ S, Simple (L x)
  /-- Every simple object has one label. -/
  existsUnique : ∀ Z : C, Simple Z → ∃! x, x ∈ S ∧ Nonempty (Z ≅ L x)
  /-- Tensoring with `X` adds a weight of the vector representation. -/
  finrank_hom : ∀ x ∈ S, ∀ y ∈ S, Module.finrank ℂ (L y ⟶ L x ⊗ X) =
    open Classical in
    if y = x then if x ∈ loop then 1 else 0
    else if ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 then 1 else 0

/-- The weights of type `D_n` in the `ε`-lattice with `x 0 + x 1 ≤ M`. -/
def weightsD (n M : ℕ) : Set (Fin n → ℤ) :=
  {x | (∀ i j : Fin n, i < j → |x j| ≤ x i) ∧ ∀ i j : Fin n, i.val = 0 → j.val = 1 → x i + x j ≤ M}

/-- The weights of type `B_n` in the `ε`-lattice with `x 0 ≤ M` and, if `two`, `x 0 + x 1 ≤ M`. -/
def weightsB (n : ℕ) (two : Bool) (M : ℕ) : Set (Fin n → ℤ) :=
  {x | (∀ i j : Fin n, i ≤ j → 0 ≤ x j ∧ x j ≤ x i) ∧
    ∀ i j : Fin n, i.val = 0 → (two = true → j.val = 1 → x i + x j ≤ M) ∧ x i ≤ M}

end TubaWenzl
