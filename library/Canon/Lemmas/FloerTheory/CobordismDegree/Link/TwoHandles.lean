/-
The trace of a framed link is a cylinder with two-handles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Pairing
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Handle

/-!
# The trace of a framed link has two-handles

The handles of the trace of a framed link are disjoint positively oriented two-handles attached to
the cylinder.

## Main results

* `FloerTheory.CobordismDegree.IsLinkBordism.isTwoHandles`.
-/

open Set Metric Filter Topology
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

/-- **The handles of the trace of a framed link** are attached to the cylinder. -/
theorem IsLinkBordism.isTwoHandles (hS : IsLinkBordism S W c h) :
    IsTwoHandles W.orientation (range c) h where
  isClosed := hS.1.isClosed_range
  continuousOn := hS.2.1
  eq_of_eq := hS.eq_of_eq
  compl_eq := hS.compl_range
  isBoundaryPoint a q hq hq1 := by
    obtain ⟨y, hy⟩ := hS.handle_mem_range_outEnd a hq.1 (mem_sphere_zero_iff_norm.2 hq1)
    show (𝓡∂ 4).IsBoundaryPoint (h a (q.1, q.2))
    rw [← hy]
    exact W.isBoundaryPoint_outEnd y
  isInteriorPoint a q hq := hS.isInteriorPoint_handle a hq
  hasLocalSign a x hx := by
    obtain ⟨g, i, U, hg, hgS, hU, his, hio, -⟩ := hS.exists_beltCharts
    have key := fun y hy => preservesAt_of_hasBeltChart (h := h a) (S := S a) (q := y)
      (hS.2.2.2.2.2.2.2.2.1 a)
      ⟨g a, i, U, fun z hz v => ⟨(hg a z hz v).1, (hg a z hz v).2.1⟩, hgS a, hU, his, hio⟩ hy
    have hO : IsOpen (planes ⁻¹' (ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1)) :=
      (isOpen_ball.prod isOpen_ball).preimage planes.continuous
    have hc : ContinuousOn (fun x => h a (planes x))
        (planes ⁻¹' (ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1)) :=
      ((hS.2.1 a).mono (prod_mono ball_subset_closedBall ball_subset_closedBall)).comp
        planes.continuous.continuousOn fun x hx => hx
    exact Manifold.Orientation.hasLocalSign_of_preservesAt (key x hx).2 (key x hx).1
      (eventually_of_mem (hO.mem_nhds hx) fun y hy => hc.continuousAt (hO.mem_nhds hy))

end FloerTheory.CobordismDegree

end
