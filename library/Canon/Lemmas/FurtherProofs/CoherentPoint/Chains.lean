import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Cochains of a small category with coefficients in a functor

A chain `e₀ ← e₁ ← ⋯ ← eₙ` of arrows of a small category `E` is an object of
`ComposableArrows Eᵒᵖ n`. For a functor `F` on `E` an `n`-cochain takes each such chain to an
element of `F(e₀)`. The `i`-th face of a chain starts at `e₀`, or at `e₁` for `i = 0`, so that `F`
carries the value at the face to `F(e₀)`.

## Main definitions

* `CoherentPoint.faceHom`: the arrow from the first object of a face to the first object.
* `CoherentPoint.CohomologyVanishes`: every cocycle of degree `n + 1` is a coboundary.
* `CoherentPoint.IsCoherent`: a simplex of a functor to simplicial sets for every chain, the faces
  of which are the values at the faces of the chain.
-/

open CategoryTheory Simplicial Opposite

namespace CoherentPoint

variable {E : Type} [SmallCategory E]

/-- The arrow from the first object of the `i`-th face of a chain to the first object of the
chain: an identity for `i ≠ 0`, and the first arrow of the chain for `i = 0`. -/
abbrev faceHom {n : ℕ} (s : ComposableArrows Eᵒᵖ (n + 1)) (i : Fin (n + 2)) :
    (ComposableArrows.left ((nerve Eᵒᵖ).δ i s)).unop ⟶ s.left.unop :=
  (s.map (homOfLE (Fin.zero_le (i.succAbove 0)))).unop

/-- The cohomology of `E` with coefficients in `A` vanishes in degree `n + 1`: every cocycle of
this degree is a coboundary. -/
def CohomologyVanishes (A : E ⥤ AddCommGrpCat.{0}) (n : ℕ) : Prop :=
  ∀ c : ∀ s : ComposableArrows Eᵒᵖ (n + 1), A.obj s.left.unop,
    (∀ s : ComposableArrows Eᵒᵖ (n + 2),
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • A.map (faceHom s i) (c ((nerve Eᵒᵖ).δ i s)) = 0) →
    ∃ b : ∀ s : ComposableArrows Eᵒᵖ n, A.obj s.left.unop, ∀ s : ComposableArrows Eᵒᵖ (n + 1),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.map (faceHom s i) (b ((nerve Eᵒᵖ).δ i s)) = c s

/-- A family of simplices of the values of `X`, one for every chain of arrows of `E`, is coherent
when the faces of the simplex of a chain are the simplices of the faces of the chain. -/
def IsCoherent (X : E ⥤ SSet.{0})
    (x : ∀ (n : ℕ) (s : ComposableArrows Eᵒᵖ n), (X.obj s.left.unop) _⦋n⦌) : Prop :=
  ∀ (n : ℕ) (s : ComposableArrows Eᵒᵖ (n + 1)) (i : Fin (n + 2)),
    (X.obj s.left.unop).δ i (x (n + 1) s) =
      (X.map (faceHom s i)).app _ (x n ((nerve Eᵒᵖ).δ i s))

end CoherentPoint
