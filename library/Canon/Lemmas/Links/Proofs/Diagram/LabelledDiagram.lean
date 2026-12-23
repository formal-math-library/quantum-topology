import Canon.Lemmas.Diagram.TrackedChain
import Canon.Published.LinkDiagram.Labelled

/-!
# Link diagrams with labelled components: the two structures are the same

`Diagram.PD.LabelledCode` and `Published.LinkDiagram.Labelled` both consist of a planar diagram
code, the directions of its components, and different labels for different components.

## Main results

* `Published.Links.LabelledDiagram.equiv`: the two structures are equivalent.
-/

open Diagram

namespace Published.Links.LabelledDiagram

variable {ι : Type*}

/-- **The two notions of a link diagram with labelled components agree**: a
`Diagram.PD.LabelledCode` is a `Published.LinkDiagram.Labelled` with the same code, the same
directions and the same labels. -/
def equiv : PD.LabelledCode ι ≃ LinkDiagram.Labelled ι where
  toFun X := ⟨X.code, X.orient, X.label, X.label_injective⟩
  invFun Y := ⟨Y.code, Y.orientation, Y.label, Y.label_injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem code_equiv (X : PD.LabelledCode ι) : (equiv X).code = X.code := rfl

@[simp]
theorem orientation_equiv (X : PD.LabelledCode ι) : (equiv X).orientation = X.orient := rfl

@[simp]
theorem label_equiv (X : PD.LabelledCode ι) : (equiv X).label = X.label := rfl

end Published.Links.LabelledDiagram
