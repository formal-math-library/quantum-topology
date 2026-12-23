/-
The cylinder over a slice as a manifold with two ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LateCutoff
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EitherSign

/-!
# The cylinder as a manifold with two ends

The cylinder over a slice is also a manifold with two ends.  If it is cut far out on one of its ends,
the pieces are those of a cylinder which is cut at early or at late times.  So the linearised
monopole equations over the cylinder have the same limits at the two ends.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.pieces_inl`,
  `FurtherProofs.MonopoleKnot.SliceDatum.pieces_inr`: **the ends** are cut like the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.lines_subset_operators`: **the operators over the
  cylinder** have these limits at the two ends.
-/

open scoped Manifold ContDiff
open Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {N : SliceDatum}

private theorem mem_target_map {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × N.Slice} (hp : 4 < ε * p.1) :
    p ∈ (N.metric.cylinderEnd ε hε).map.target := by
  have h1 : (p.1 + -ε, p.2) ∈ (N.metric.cylinderEnd ε hε).map.source :=
    ((N.metric.cylinderEnd ε hε).mem_source_map _).2 (by
      show 0 < ε * (p.1 + -ε)
      linarith)
  have h2 : (N.metric.cylinderEnd ε hε).map (p.1 + -ε, p.2) = p :=
    Prod.ext (neg_add_cancel_right p.1 ε) rfl
  exact h2 ▸ (N.metric.cylinderEnd ε hε).map.map_source h1

/-- **The late end** is cut like the cylinder. -/
theorem pieces_inr (h : (1 : ℝ) * 1 = 1) : N.cylinder.pieces (.inr ()) = N.cuts 1 h (-2) := by
  refine funext fun r => LongNeck.pieces_eq (fun p => ?_) (fun _ => rfl) fun p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => 1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans (congrArg _ ?_)
    · show 1 * (p.1 + 1) = 1 * p.1 + 1
      ring
    · show _ = (1 * p.1 + 2 * -2) / r - 1
      ring
  · show p.1 + 1 * (2 * r + 3) + 1 = p.1 + 1 * (2 * r - 2 * -2)
    ring

/-- **The early end** is cut like the cylinder. -/
theorem pieces_inl (h : (-1 : ℝ) * -1 = 1) :
    N.cylinder.pieces (.inl ()) = N.cuts (-1) h (-2) := by
  refine funext fun r => LongNeck.pieces_eq (fun p => ?_) (fun _ => rfl) fun p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => -1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans (congrArg _ ?_)
    · show -1 * (p.1 + -1) = -1 * p.1 + 1
      ring
    · show _ = (-1 * p.1 + 2 * -2) / r - 1
      ring
  · show p.1 + -1 * (2 * r + 3) + -1 = p.1 + -1 * (2 * r - 2 * -2)
    ring

/-- An operator over the cylinder splits into itself and its limit. -/
private theorem isSplitting_cuts {ε : ℝ} (hε : ε * ε = 1) {K : N.spinc.pairs.jets →L[ℝ]
    Lp PairSpace 2 N.metric.cylinder.volume} {β : N.ZeroTerm} {s : N.Label}
    (hK : K ∈ N.lines ε hε β s.term) (a : ℝ) :
    IsSplitting atTop (N.cuts ε hε a) (fun _ => K) (K.prodMap s.operator) :=
  MetricBundle.isSplitting_of_mem_lineOperators (a := a) N.isIdentification_pairs hK

private theorem isSplitting_pieces {K : N.spinc.pairs.jets →L[ℝ]
    Lp PairSpace 2 N.metric.cylinder.volume} {s t : N.Label}
    (hK : K ∈ N.lines 1 (one_mul 1) s.term t.term) :
    IsSplitting atTop (N.cylinder.pieces (.inl ())) (fun _ => K) (K.prodMap s.operator) ∧
      IsSplitting atTop (N.cylinder.pieces (.inr ())) (fun _ => K) (K.prodMap t.operator) := by
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  exact ⟨(congrArg (fun P => IsSplitting atTop P (fun _ => K) (K.prodMap s.operator))
      (pieces_inl h)).mpr (isSplitting_cuts h ((lines_of_neg (one_mul 1) h rfl _ _).ge hK) (-2)),
    (congrArg (fun P => IsSplitting atTop P (fun _ => K) (K.prodMap t.operator))
      (pieces_inr (one_mul 1))).mpr (isSplitting_cuts (one_mul 1) hK (-2))⟩

/-- **The operators over the cylinder** have the same limits if the cylinder is a manifold with two
ends. -/
theorem lines_subset_operators
    (x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Label) :
    N.lines 1 (one_mul 1) (Label.term (N := N) (x (.inl ()))) (Label.term (N := N) (x (.inr ()))) ⊆
      N.cylinder.operators x 1 := by
  intro K hK
  have h0 : ∀ k : Unit ⊕ Unit, IsSplitting atTop (N.cylinder.pieces k) (fun _ => K)
      (K.prodMap (x k).operator)
    | .inl _ => (isSplitting_pieces hK).1
    | .inr _ => (isSplitting_pieces hK).2
  have h1 : N.spinc.metricOperator 1 = N.spinc.pairs.diracOperator pairSymbol 0 :=
    MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one
  obtain ⟨b, -, -, rfl⟩ := hK
  have h2 := N.cylinder.isEndSystem.mem_endClass_of_isSplitting _ _ h0
  exact (congrArg (fun D => _ ∈ endClass atTop N.cylinder.pieces D fun k => (x k).operator) h1).mpr
    h2

end SliceDatum

end FurtherProofs.MonopoleKnot
