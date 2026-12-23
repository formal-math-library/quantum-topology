import Canon.Lemmas.Links2.Proofs.RibbonGraph.Evaluation
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree

/-!
# The values of ribbon diagrams without coupons

The proofs give a ribbon diagram without coupons the value of its class of framed tangles
(`RibbonGraphB.Diagram.freeVal`).  When it has no closed ribbons either, this is the official value
of every expression that presents the diagram; there always is one, by `exists_isExpression`.

## Main results

* `Published2.Links.RibbonGraph.IsExpression.freeVal_eq`: the two values agree.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [Preadditive V]
  [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V} {A B : Boundary V}
  {D : Diagram A B} {T : RibbonDiagramB V (listRow A.colWord) (listRow B.colWord)}

/-- **The two values agree** on the diagrams without coupons and without closed ribbons: the value
of the class of framed tangles of such a diagram is the value, under the functor of Reshetikhin and
Turaev, of every expression that presents the diagram. -/
theorem IsExpression.freeVal_eq (h : IsExpression D T) (hθ : TensorCat.IsRibbon θ)
    (h0 : D.graph.coupons = 0) (hD : ∀ r, D.graph.annular r = false) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    D.freeVal hθ h0 hA hB =
      eqToHom (evalObj_eq_obj A) ≫ eval θ T ≫ eqToHom (evalObj_eq_obj B).symm :=
  (Diagram.val_eq_freeVal hθ h0 hA hB).symm.trans (h.val_eq hθ hD hA hB)

end Published2.Links.RibbonGraph

end
