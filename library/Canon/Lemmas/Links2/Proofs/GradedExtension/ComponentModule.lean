import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralComponent
import Canon.Published2.GradedExtension.Component

/-!
# The components of a graded extension as module categories

An extension `D` of a fusion category `C` by a group `G` is the direct sum of its components, and
`C`, as the component of degree one, acts on each of them from both sides. The proofs about central
structures on extensions use the left module category of a component under the name
`TensorCat.GradedExtension.componentModule`.

## Main results

* `Published2.Links.GradedExtension.component_eq`: the bimodule category of the proofs is the
  official one.
* `Published2.Links.GradedExtension.componentModule_eq`: the module category of the proofs is its
  left part.
-/

universe w t

namespace Published2.Links.GradedExtension

open TensorCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- The component of degree `g` of a graded extension, as a bimodule category over the fusion
category `C`: the one of the proofs is the official one, for all extensions and all degrees. -/
theorem component_eq (E : TensorCat.GradedExtension C G) (g : G) :
    E.component g = Published2.GradedExtension.component E g :=
  rfl

/-- The left module category of the proofs is the official component with its left action. -/
theorem componentModule_eq (E : TensorCat.GradedExtension C G) (g : G) :
    E.componentModule g =
      { carrier := (Published2.GradedExtension.component E g).carrier
        leftAction := (Published2.GradedExtension.component E g).leftAction
        isFiniteAbelian := (Published2.GradedExtension.component E g).isFiniteAbelian
        isSemisimple := E.isSemisimple_component g
        leftAction_bilinear := (Published2.GradedExtension.component E g).leftAction_bilinear } :=
  rfl

end Published2.Links.GradedExtension
