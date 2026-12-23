import Canon.Lemmas.BraidedDualizability.MopDual.Evaluation
import Canon.Published3.ModuleCategory.Flip

/-!
# A monoidal category as a module category over its enveloping category

A monoidal category `C` carries a left action of `C × Cᴹᵒᵖ` and a right action of `Cᴹᵒᵖ × C`, by
tensoring on both sides. The proofs build them by hand, in `TensorCat.twoSidedLeftAction` and
`TensorCat.twoSidedRightAction`, and use them for the evaluation and the coevaluation of a tensor
category in the presentable setting. They are the official flips `Published3.flipToLeft` and
`Published3.flipToRight` of the identity bimodule category of `C`, with the same associators and
unit isomorphisms.

## Main statements

* `Published2.Links.BimoduleFlip.twoSidedLeftAction_eq`, `twoSidedRightAction_eq`: for all monoidal
  categories.
* `Published2.Links.BimoduleFlip.envelopingLeftAction_eq`, `envelopingRightAction_eq`: for tensor
  categories in the presentable setting.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published2.Links.BimoduleFlip

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The left action of `C × Cᴹᵒᵖ` on `C` from both sides is the official one. -/
theorem twoSidedLeftAction_eq :
    TensorCat.twoSidedLeftAction C = Published3.flipToLeft C C C := by
  unfold TensorCat.twoSidedLeftAction Published3.flipToLeft
  congr 2
  funext c c' d d' f g
  exact ((Published3.flipToLeft C C C).actionHom_def f g).symm

/-- The right action of `Cᴹᵒᵖ × C` on `C` from both sides is the official one. -/
theorem twoSidedRightAction_eq :
    TensorCat.twoSidedRightAction C = Published3.flipToRight C C C := by
  unfold TensorCat.twoSidedRightAction Published3.flipToRight
  congr 2
  funext c c' d d' f g
  exact ((Published3.flipToRight C C C).actionHom_def f g).symm

end Monoidal

variable {k : Type u} [Field k] (C : PrTensor.TensCat k)

/-- The left action on a tensor category in the presentable setting that its evaluation extends is
the official one. -/
theorem envelopingLeftAction_eq :
    BraidedDualizability.TensDual.envelopingLeftAction C =
      Published3.flipToLeft C.carrier C.carrier C.carrier :=
  twoSidedLeftAction_eq C.carrier

/-- The right action on a tensor category in the presentable setting that its coevaluation extends
is the official one. -/
theorem envelopingRightAction_eq :
    BraidedDualizability.TensDual.envelopingRightAction C =
      Published3.flipToRight C.carrier C.carrier C.carrier :=
  twoSidedRightAction_eq C.carrier

end Published2.Links.BimoduleFlip
