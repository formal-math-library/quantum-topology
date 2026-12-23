/-
The generators of top degree of the proofs are the official ones.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree
import Canon.Published2.TopDegree

/-!
# Generators of top degree

The proofs use the notion of a generator of top degree for the two middle ones of four families of
curves on a surface.  It is the official notion for these two families.

## Main result

* `Published2.Links.TopDegree.isTopOfDegree_iff`: the two notions agree.
-/

open Set FloerAnalysis

namespace Published2.Links.TopDegree

/-- A generator of the two middle families of a diagram with four families of curves is of top
degree in the sense of the proofs exactly when it has top degree for these two families and the
basepoints of the diagram. -/
theorem isTopOfDegree_iff (Q : MultiDiagram 4) (θ : Q.Generator 1 2) :
    MinusMoves.IsTopOfDegree Q θ ↔
      HasTopDegree (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w θ.1 :=
  ⟨fun h => ⟨θ.2, fun y hy => (h ⟨y, hy⟩).imp fun _ => Exists.imp fun _ h => ⟨h.2.1, h.1, h.2.2⟩⟩,
    fun h y => (h.2 y.1 y.2).imp fun _ => Exists.imp fun _ h => ⟨h.2.1, h.1, h.2.2⟩⟩

end Published2.Links.TopDegree
