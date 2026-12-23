import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.RibbonGraph.ElementaryGraph

/-!
# The standard coupon as an elementary ribbon graph

The proofs evaluate ribbon diagrams through the standard coupon of a morphism over a centred
object, `RibbonGraphB.Diagram.standardCoupon`.  It is the elementary ribbon graph, in the sense of
`RibbonGraphB.Diagram.IsElementaryGraph`, of a coupon without ribbons on its bottom base.

## Main results

* `Published2.Links.RibbonGraph.isElementaryGraph_standardCoupon`: the standard coupon.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

open RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- For a centred object `B` and a morphism `f` from the evaluation of the empty object to that of
`B`, the standard coupon of `f` is the elementary ribbon graph of its coupon.  This coupon has the
colour `f` and carries no ribbon on its bottom base. -/
theorem isElementaryGraph_standardCoupon {B : Boundary V} (hB : B.IsCentred)
    (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj)
    (c : Fin (Diagram.standardCoupon hB f).graph.coupons) :
    (Diagram.standardCoupon hB f).IsElementaryGraph c ∧
      (Diagram.standardCoupon hB f).graph.legs c false = [] ∧
      Arrow.mk ((Diagram.standardCoupon hB f).colouring.coupon c) = Arrow.mk f := by
  refine ⟨⟨rfl, fun r => ⟨false, true, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩, ?_⟩, 1 / 2,
    fun r => ⟨_, fun s _ => ⟨rfl, rfl, rfl⟩⟩, fun q _ => rfl⟩, rfl,
    Diagram.arrow_standardCoupon_coupon hB f c⟩
  rw [Diagram.standardCoupon_strand, Bool.not_false]
  norm_num [level, vsegment]

end Published2.Links.RibbonGraph
