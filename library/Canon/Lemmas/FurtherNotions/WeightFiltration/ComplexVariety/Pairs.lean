/-
Regular functions on sets of pairs of subspaces.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic

/-!
# Regular functions on sets of pairs of subspaces

## Main definitions

* `FurtherNotions.IsRegularAt z x`: the function `z` is near `x` a quotient of polynomials in the
  Plücker coordinates.
* `FurtherNotions.ComplexVariety.IsRegularOver X ε`: the map `ε` of a set of pairs to the one-point
  compactification of `X` pulls back regular functions.
-/

open Module MvPolynomial

namespace FurtherNotions

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The function `z` on the variety `S` in a product of two Grassmannians is **regular** at the
point `x`: it is the quotient of two polynomials in the Plücker coordinates, the denominator not
zero at `x`. -/
def IsRegularAt (z : S → ℂ) (x : S) : Prop :=
  ∃ P Q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ,
    (∀ φ ψ, x.1.1.IsCoframe φ → x.1.2.IsCoframe ψ → eval (Grassmannian.pairCoord φ ψ) Q ≠ 0) ∧
    ∀ (y : S) φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
      eval (Grassmannian.pairCoord φ ψ) Q * z y = eval (Grassmannian.pairCoord φ ψ) P

/-- The map `ε` of the variety `S` to the one-point compactification of the variety `X` is
**regular** over `X`: the functions regular at the image of a point pull back to functions regular
at the point. -/
def ComplexVariety.IsRegularOver {M : Type} [TopologicalSpace M] (X : ComplexVariety M)
    (ε : S → OnePoint M) : Prop :=
  ∀ (s : S) (x : M), ε s = x → ∀ z : OnePoint M → ℂ, X.IsRegularAt (fun y => z y) x →
    FurtherNotions.IsRegularAt (z ∘ ε) s

end FurtherNotions
