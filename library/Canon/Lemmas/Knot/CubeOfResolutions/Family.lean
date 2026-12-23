/-
Families of three links indexed modulo three.
-/
import Canon.Knot.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Families of three links indexed modulo three

The links of a cube of resolutions have different numbers of components.  This file makes a
family indexed by `ℤ/3` out of three links.

## Main definitions

* `Knot.Link.ofTriple K₀ K₁ K₂`: the family with the values `K₀`, `K₁`, `K₂` at `0`, `1`, `2`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n₀ n₁ n₂ : ℕ}

/-- The family of the three links `K₀`, `K₁`, `K₂` indexed modulo `3`: its value at `0` is `K₀`,
at `1` it is `K₁` and at `2` it is `K₂`. -/
def Link.ofTriple (K₀ : Link I M n₀) (K₁ : Link I M n₁) (K₂ : Link I M n₂) :
    ∀ j : ZMod 3, Link I M (![n₀, n₁, n₂] j) :=
  Fin.cons K₀ (Fin.cons K₁ (Fin.cons K₂ finZeroElim))

/-- The member with the index `0` of the family `Knot.Link.ofTriple K₀ K₁ K₂` is `K₀`. -/
@[simp]
theorem Link.ofTriple_zero (K₀ : Link I M n₀) (K₁ : Link I M n₁) (K₂ : Link I M n₂) :
    Link.ofTriple K₀ K₁ K₂ 0 = K₀ := rfl

/-- The member with the index `1` of the family `Knot.Link.ofTriple K₀ K₁ K₂` is `K₁`. -/
@[simp]
theorem Link.ofTriple_one (K₀ : Link I M n₀) (K₁ : Link I M n₁) (K₂ : Link I M n₂) :
    Link.ofTriple K₀ K₁ K₂ 1 = K₁ := rfl

/-- The member with the index `2` of the family `Knot.Link.ofTriple K₀ K₁ K₂` is `K₂`. -/
@[simp]
theorem Link.ofTriple_two (K₀ : Link I M n₀) (K₁ : Link I M n₁) (K₂ : Link I M n₂) :
    Link.ofTriple K₀ K₁ K₂ 2 = K₂ := rfl

end Knot
