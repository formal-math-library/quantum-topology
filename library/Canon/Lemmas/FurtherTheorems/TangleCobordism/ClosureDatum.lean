import Canon.FurtherTheorems.TangleMovieMap

/-!
# Closing a marked tangle diagram by the mirror image of another one

A marked tangle diagram inside a circle and the mirror image of another one outside, with the same
end points and the strands of the second one reversed, make a marked link diagram.  Its marks are
those of the two diagrams, the end points being common, and its tensor factors those of the inside
together with the mirror images of those of the outside, in any order.

## Main definitions

* `FurtherTheorems.TangleCobordism.mirrorKind`: the kind of the mirror image of a factor.
* `FurtherTheorems.TangleCobordism.ClosureDatum`: a marked link diagram as the union of a marked
  tangle diagram and the mirror image of another one.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The kind of the mirror image of a tensor factor: a crossing changes its sign. -/
abbrev mirrorKind : Bool ⊕ (Unit ⊕ Unit) → Bool ⊕ (Unit ⊕ Unit)
  | .inl s => .inl (!s)
  | .inr k => .inr k

/-- The marked link diagram `m` is the union of the marked tangle diagram `D₁` and the mirror image
of the marked tangle diagram `D₀`: its marks are those of the two diagrams, the end points in
common, and its tensor factors are those of `D₁` and the mirror images of those of `D₀`, with the
marks at their ends in the opposite order. -/
structure ClosureDatum {X : Σ P : Diagram.PD, P.Orientation} (D₀ D₁ : MarkedCode ε)
    (m : LinkMarking X) where
  /-- The marks of the mirror image. -/
  mark₀ : D₀.Mark → m.MarkVar
  /-- The marks of the inside. -/
  mark₁ : D₁.Mark → m.MarkVar
  mark₀_injective : Function.Injective mark₀
  mark₁_injective : Function.Injective mark₁
  /-- Every mark is one of the outside or of the inside. -/
  exists_mark : ∀ x, (∃ y, mark₀ y = x) ∨ ∃ y, mark₁ y = x
  /-- The common marks are the end points. -/
  mark_eq_iff : ∀ x y, mark₀ x = mark₁ y ↔
    ∃ p, x = D₀.marking.boundaryMark D₀.orientation p ∧
      y = D₁.marking.boundaryMark D₁.orientation p
  /-- The tensor factors are those of the outside and of the inside. -/
  factor : m.Position ≃ D₀.Position ⊕ D₁.Position
  kind₀ : ∀ r, m.kind (factor.symm (.inl r)) = mirrorKind (D₀.kind r)
  kind₁ : ∀ r, m.kind (factor.symm (.inr r)) = D₁.kind r
  ends₀ : ∀ r, m.ends (factor.symm (.inl r)) = ((D₀.ends r).map mark₀).reverse
  ends₁ : ∀ r, m.ends (factor.symm (.inr r)) = (D₁.ends r).map mark₁

end FurtherTheorems.TangleCobordism
