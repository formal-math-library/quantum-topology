import Canon.Lemmas.Hecke.Seminormal.MatrixUnits
import Canon.Lemmas.Links.Young.StandardTableau
import Canon.Published.Young.TableauOfSize

/-!
# Standard Young tableaux with a given number of cells

`Published.Young.TableauOfSize m` consists of a Young diagram and a standard numbering of its cells
by `0, …, m - 1`. `HeckeAlgebraB.Seminormal.Tab m` consists of a Young diagram with `m` cells and
the list of its cells in the order of such a numbering. The two types are equivalent.

## Main results

* `Published.Links.TableauOfSize.tabEquiv`: the equivalence.
* `Published.Links.TableauOfSize.tabEquiv_shape`, `Published.Links.TableauOfSize.tabEquiv_cell`: it
  keeps the shape and the cells.
-/

namespace Published.Links.TableauOfSize

open HeckeAlgebraB.Seminormal Young

variable {m : ℕ}

/-- The shape of a standard Young tableau with `m` cells has `m` cells. -/
theorem card_shape (t : Young.TableauOfSize m) : t.shape.card = m := by
  simpa using Fintype.card_congr t.filling.1

variable (m) in
/-- The standard Young tableaux with `m` cells `Published.Young.TableauOfSize m` are the tableaux
`HeckeAlgebraB.Seminormal.Tab m`: the shape is the same Young diagram, and the numbering of its
cells corresponds to the list of its cells. -/
noncomputable def tabEquiv : Young.TableauOfSize m ≃ Tab m where
  toFun t := ⟨⟨t.shape, card_shape t⟩,
    StandardTableau.stdEquiv t.shape.isLowerSet.ordConnected t.filling⟩
  invFun t := ⟨t.1.1, (StandardTableau.stdEquiv t.1.1.isLowerSet.ordConnected).symm t.2⟩
  left_inv t := congrArg (Young.TableauOfSize.mk t.shape) (Equiv.symm_apply_apply _ _)
  right_inv t := congrArg (Sigma.mk t.1) (Equiv.apply_symm_apply _ _)

/-- The equivalence `tabEquiv` keeps the shape of a tableau. -/
theorem tabEquiv_shape (t : Young.TableauOfSize m) : (tabEquiv m t).1.1 = t.shape :=
  rfl

/-- The equivalence `tabEquiv` keeps the cell with a given number. -/
theorem tabEquiv_cell (t : Young.TableauOfSize m) (i : Fin m) :
    (tabEquiv m t).2.1 i = t.filling.1.symm i :=
  rfl

end Published.Links.TableauOfSize
