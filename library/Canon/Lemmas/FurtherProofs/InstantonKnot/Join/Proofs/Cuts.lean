/-
The two ways to cut the join of the cylinder over slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.LinedJoin
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Cuts of the join

The join of the cylinder over slices is cut along the boundaries of the tubes into a ring and the
rest, which is also a part of the cylinder.  At time zero it is cut along the new slices.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceCrossing.TubeCut J`: the cuts along the tubes.
* `FurtherProofs.InstantonKnot.SliceCrossing.IsProjection C θ`: the projection to the circle.
* `FurtherProofs.InstantonKnot.SliceCrossing.IsTop C g j D x`: classes in the top summands.
* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut J`: the cut at time zero.
* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.IsPast`: the bordism from the old slices to
  the new ones.
-/

open scoped Manifold ContDiff
open Set Manifold Function InstantonFloer.Admissible
open Manifold3 (realLine)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open InstantonKnot.Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}

/-- The cylinder over the slices and the join are cut along the boundaries of the tubes.  The part
outside the tubes is the same. -/
structure TubeCut (J : C.Join) where
  /-- A metric on the cylinder. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × C.Source) 4
  isOriented : frame.IsOriented (realLine.prod C.sourceOrientation)
  /-- The necks. -/
  neck : Bool → OpenPartialHomeomorph (ℝ × C.product.Space) (ℝ × C.Source)
  /-- The part in the tubes. -/
  inner : Set (ℝ × C.Source)
  /-- The part outside the tubes. -/
  outer : Set (ℝ × C.Source)
  /-- The ends of the cylinder. -/
  incoming (i : Empty ⊕ ι) : OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) (ℝ × C.Source)
  outgoing (i : Empty ⊕ ι) : OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) (ℝ × C.Source)
  /-- The ends of the join. -/
  incoming' (i : Empty ⊕ ι) : OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) J.Space
  outgoing' (i : Empty ⊕ ι) : OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) J.Space
  isLineCut : IsLineCut frame (fun p => C.line p.2) incoming outgoing neck inner outer
  isLineCut_join : IsLineCut J.frame J.line incoming' outgoing' (fun b => (neck b).trans J.left)
    (J.right '' {p | Real.exp (-(4 * Real.pi)) < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (4 * Real.pi)})
    (J.left '' outer)
  incoming_apply (i : ι) (p : ℝ × (N i).Space) : incoming (.inr i) p = C.early i p
  outgoing_apply (i : ι) (p : ℝ × (N i).Space) : outgoing (.inr i) p = C.late i p
  incoming_apply' (i : ι) (p : ℝ × (N i).Space) : incoming' (.inr i) p = J.left (C.early i p)
  outgoing_apply' (i : ι) (p : ℝ × (N i).Space) : outgoing' (.inr i) p = J.left (C.late i p)
  neck_apply (b : Bool) : ∀ p ∈ (neck b).source, neck b p = collarTube C.collar
    (copy b (C.productEquiv p.2).1,
      fold ((Real.exp (2 * Real.pi * (p.1 + 2)) : ℝ) * (C.productEquiv p.2).2))
  outer_subset : outer ⊆ J.left.source
  mem_outer_of_lt (p : ℝ × C.Source) : far < |p.1| → p ∈ outer
  mem_outer (b : Bool) (s : C.Surface) (w : ℂ) : Real.exp (4 * Real.pi) < ‖w‖ →
    collarTube C.collar (copy b s, fold w) ∈ outer

/-- The map `θ` on the product goes once round the circle. -/
def IsProjection (C : SliceCrossing N N') (θ : C.product.Space → ℂ) : Prop :=
  IsCircleMap θ ∧ ∀ s x, θ (C.productMap (s, x)) = Complex.exp (2 * Real.pi * x * .I)

/-- The classes `x` lie in the top summands of the two copies of the surface, which lie in the
slices `j b` and are dual to the maps `D b`. -/
structure IsTop (C : SliceCrossing N N') (g : ℤ) (j : Bool → ι) (D : Bool → C.Source → ℂ)
    (x : ∀ i, (N i).homology) : Prop where
  mem_range (b : Bool) (s : C.Surface) : C.collar (copy b s, 0) ∈ range (C.slice (j b))
  isCircleMap (b : Bool) : IsCircleMap (D b)
  isDual (b : Bool) : IsDual (D b) fun p : C.Surface × ℝ => C.collar (copy b p.1, p.2)
  mem (b : Bool) : x (j b) ∈
      topEigenspace ((N (j b)).orientation.muOfMap fun y => D b (C.slice (j b) y))
    (N (j b)).orientation.muPoint g

/-- The join is cut at time zero into the part with negative and that with positive times. -/
structure TimeCut (J : C.Join) where
  /-- The necks. -/
  neck (k : ι') : OpenPartialHomeomorph (ℝ × (N' k).Space) J.Space
  incoming (i : ι ⊕ Empty) : OpenPartialHomeomorph (ℝ × (Sum.elim N noSlice i).Space) J.Space
  outgoing (i : Empty ⊕ ι) : OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) J.Space
  isLineCut : IsLineCut J.frame J.line incoming outgoing neck {z | J.time z < 0} {z | 0 < J.time z}
  incoming_apply (i : ι) (p : ℝ × (N i).Space) : incoming (.inl i) p = J.left (C.early i p)
  outgoing_apply (i : ι) (p : ℝ × (N i).Space) : outgoing (.inr i) p = J.left (C.late i p)
  time_neck (k : ι') (t : ℝ) (y : (N' k).Space) : |t| < 1 → J.time (neck k (t, y)) = t
  neck_apply (k : ι') (t : ℝ) (y : (N' k).Space) (x : C.Source) : |t| < 1 →
    x ∉ range (fun p => C.collar (p, 0)) → C.slice' k y = C.glue x → neck k (t, y) = J.left (t, x)

/-- The bordism `W` is the part with negative times. -/
def TimeCut.IsPast {J : C.Join} (r : TimeCut J) (W : Bordism N N') : Prop :=
  ∃ a S, W.IsLined J.frame J.line {z | J.time z < 0} (fun i p => J.left (C.early i p))
    (fun k => lateEnd (r.neck k)) a S

end FurtherProofs.InstantonKnot.SliceCrossing
