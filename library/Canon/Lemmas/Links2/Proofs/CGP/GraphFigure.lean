/-
The figure of an embedded ribbon graph of the proofs.
-/
import Canon.Bridge.Proofs.CGP.State.Reading

/-!
# The figure of an embedded ribbon graph

The ribbon graphs of the proofs are numbered strands and coupons in a 3-manifold. The official
figure of a ribbon graph forgets the numbering and the parametrisation of the strands: it is a set
of coloured points with directions and framing vectors, together with the squares of the coupons.

## Main definitions

* `Published2.Links.CGP.graphFigure`: the official figure of a ribbon graph of the proofs.
-/

open Set CGP QuantumGroup.UnrolledSl2
open RibbonGraphB (tensorList unitSquare)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (Canon.collarModel 2) ∞ M]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The figure of a ribbon graph `G` of the proofs in the official manifold `X`, onto which the map
`J` carries the manifold of `G`. Its points are those of the strands inside the manifold, each with
its colour, the positive multiples of the velocity, and the framing vector up to a positive factor
and a multiple of the velocity. Its squares are those of the coupons with their labels. -/
def graphFigure (J : M → X)
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) M) :
    ManifoldFigure r X :=
  ({z | ∃ e, ∃ t ∈ G.domain e, (Canon.collarModel 2).IsInteriorPoint (G.curve e t) ∧
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨J (G.curve e t),
          a • mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J (G.curve e t) (G.velocity e t),
          b • mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J (G.curve e t) (G.band e t).2 +
            c • mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J (G.curve e t) (G.velocity e t),
          Bridge.ofOtherObj (G.strandColour e)⟩},
    {w | ∃ k, w.1 = J ∘ unitSquare.domRestrict (G.coupon k) ∧
      ∃ (s t : List (Canon.TangleEnd (WeightModuleB r)))
        (hX : w.2.left = tensorList (s.map (Canon.endObject id)))
        (hY : w.2.right = tensorList (t.map (Canon.endObject id))),
        G.label k = (Bridge.transfer r).boxLabel s t hX hY w.2.hom})

end Published2.Links.CGP
