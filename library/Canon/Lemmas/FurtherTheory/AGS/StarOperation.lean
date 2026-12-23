import Canon.AGS.ModuliAlgebra

/-!
# `*`-operations on the invariant elements of an algebra

## Main definitions

* `AGS.IsStarOperation k s`: the map `s` is a conjugate-linear involution of the invariant elements
  that reverses products.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace AGS

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The map `s` is a `*`-operation on the invariant elements of the algebra `A`: a conjugate-linear
involution that reverses products. -/
def IsStarOperation [StarRing k] {A : C} [MonObj A] (s : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A)) : Prop :=
  (∀ x y, s (x + y) = s x + s y) ∧ (∀ (a : k) x, s (a • x) = star a • s x) ∧
    (∀ x, s (s x) = x) ∧ ∀ x y, s (invariantMul x y) = invariantMul (s y) (s x)

end AGS
