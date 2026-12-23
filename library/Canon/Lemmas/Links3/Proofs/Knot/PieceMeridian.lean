/-
The meridians of a link piece are peripheral classes of the link.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.LinkPieceReading
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.PieceReading
import Canon.Published3.Knot.PeripheralClass

/-!
# Meridians of a link piece

The piece of a tube of a link in the 3-sphere is the complement of the link.  The class
`SeibergWitten.TorsionSide.pieceMeridianH1 T i` of a meridian in its homology is the peripheral
class of type `(1, 0)`.

## Main results

* `Published3.Links.PieceMeridian.pieceMeridianH1_eq`: the two classes agree.
-/

open scoped Manifold
open SingularHomology FundamentalGroup AlgebraicTopology SeibergWitten.TorsionSide

namespace Published3.Links.PieceMeridian

/-- **The class of the `i`-th meridian in the piece of a link in the 3-sphere is the class of the
curve of type `(1, 0)` on the torus of the `i`-th component.** -/
theorem pieceMeridianH1_eq {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (i : Fin n) : pieceMeridianH1 T i = Published3.peripheralClass T i 1 0 := by
  rw [Published3.peripheralClass, cycleClass_ofSimplex_one ℤ _ (by simp), pieceMeridianH1,
    ← integralH1.map_comp_apply]
  refine (map_circleGenerator_eq_loopClass _ (Path.refl _) _ fun t => Subtype.ext ?_).trans
    (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ _ _)
  refine Eq.trans ?_ ((T.coe_torusLoop i 1 0 t).symm.trans
    (congrArg (fun r => (T.torusLoop i 1 0 r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (stdSimplexHomeomorphUnitInterval.apply_symm_apply t).symm))
  show punctMap T i (((1 : Circle), Circle.exp (2 * Real.pi * t)), 0) = _
  rw [← Circle.exp_zero, punctMap_exp]
  push_cast
  ring_nf

end Published3.Links.PieceMeridian
