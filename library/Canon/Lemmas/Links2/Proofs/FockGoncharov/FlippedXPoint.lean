import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Pass

/-!
# A tropical point of the `X`-space in the chart of a flipped graph

`FGDuality.IXFlip.flipPoint k l` is the point `l` of the `X`-space with integral tropical values,
read on the graph flipped at the edge `k`: it has the coordinates of `l` in all charts of the atlas.

## Main results

* `Published2.Links.FlippedXPoint.chart_flipPoint`.
-/

open FockGoncharov ConjectureProofs.FGDuality.IXFlip

namespace Published2.Links.FlippedXPoint

/-- **The point in the chart of the flipped graph.** The coordinates of the flipped point in a chart
of the flipped graph are those of the point in the same chart of the graph. -/
theorem chart_flipPoint {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (k : E)
    (l : XTropicalPoint Γ) (w : List E) : (flipPoint k l).chart w = l.chart (k :: w) := by
  rw [XTropicalPoint.chart_eq, XTropicalPoint.chart_eq]
  rfl

end Published2.Links.FlippedXPoint
