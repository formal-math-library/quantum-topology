import Canon.Lemmas.Jacobi.ProductLaws
import Canon.RingTheory.GradedCompletion

/-!
# Diagrams as elements of the completed space of diagrams

The class of a diagram `D` is an element of degree `deg D` of the space of diagrams, so it gives
an element of the completed space: the formal sum whose only term is the class of `D`, in the
degree of `D`.

## Main definitions

* `Jacobi.TangleSpace.termOf k κ D`: the class of `D` as an element of the completed space.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The class of a diagram `D` as an element of the completed space of diagrams: the formal sum
whose term of degree `deg D` is the class of `D` and whose other terms are zero. -/
def termOf (D : TangleDiagram S) : GradedCompletion.space (degreePart k κ) :=
  ⟨fun d => if d = D.degree then of k κ D else 0, fun d => by
    change (if d = D.degree then of k κ D else 0) ∈ degreePart k κ d
    split_ifs with h
    · exact h ▸ of_mem_degreePart k κ D
    · exact Submodule.zero_mem _⟩

/-- The term of degree `deg D` of the class of `D` in the completed space is the class of `D`. -/
theorem termOf_apply_degree (D : TangleDiagram S) :
    (termOf k κ D : ℕ → TangleSpace k κ) D.degree = of k κ D :=
  if_pos rfl

/-- The terms of the other degrees of the class of `D` in the completed space are zero. -/
theorem termOf_apply_of_ne (D : TangleDiagram S) {d : ℕ} (h : d ≠ D.degree) :
    (termOf k κ D : ℕ → TangleSpace k κ) d = 0 :=
  if_neg h

end TangleSpace

end Jacobi

end
