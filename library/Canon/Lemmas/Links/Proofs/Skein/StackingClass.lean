import Canon.Lemmas.Links.Proofs.Skein.Stacking
import Canon.Lemmas.Skein.StackingClass

/-!
# Two constructions of the stacking product of classes of relative graphs

The stacking product of two classes of relative graphs in `X × [0, 1]` is the class of the stacking
of representatives. `Skein.RelGraphIn.stack` and `Published.Skein.stack` stack the representatives
in two different ways, with isomorphic results.

## Main result

* `Published.Links.StackingClass.stack_eq`: the two products are equal.
-/

namespace Published.Links.StackingClass

/-- The stacking products `Skein.RelGraphIn.stack` and `Published.Skein.stack` of classes of
relative graphs are equal, for every space `X`, base point `x₀` and valency `n`. -/
theorem stack_eq {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} :
    (_root_.Skein.RelGraphIn.stack (X := X) (x₀ := x₀) (n := n)) = Skein.stack :=
  funext₂ (Quot.ind fun f => Quot.ind (Stacking.mk_stack f))

end Published.Links.StackingClass
