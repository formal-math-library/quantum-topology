/-
Two points on the two sides of a circle of a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopActions
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Parts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Regions
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Two points on the neck

On a triple stabilised with the circles of a thin triple, a point of a thin region of the torus and
the old basepoint are on the two sides of the circle between them.  Off the circles of the last
family and those of one other family they are in one region.

## Main results

* `FurtherProofs.NeckTriangles.pairOff_thinCircles`: the two points pair off.
-/

open Set Metric HeegaardFloer

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {h R : ℝ} {q : Fin 3 → ℂ}

/-- **The two points on the neck pair off** in the regions of the last family and another one. -/
theorem pairOff_thinCircles (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) {m : Fin D.k}
    (hm : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) (a : Fin 3) {i : Fin 3}
    (hi : i ≠ 2) :
    PairOff (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem) i 2
      ![newMap c (AngleTorus.proj (q a)), oldMap c (D.w m)] := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  set T := thinCircles h0 h1 hq
  set M := modelMultiDiagram D c hc hdis T.isTorusSystem
  have hmark : AngleTorus.proj (q a) ∈ markDiscs T.mark (2 * T.radius) :=
    mem_image_of_mem _ (mem_iUnion.2 ⟨a, mem_closedBall_self (by linarith [T.radius_pos])⟩)
  refine pairOff_pair (mem_offCurves_of_notMem_circleUnion (newMap_notMem_circleUnion T hmark)) ?_
  have hclosed : ∀ j, IsClosed (Manifold3.circleSet (D.curve j)) := fun j =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily_curve j).continuous k)).isClosed
  have hsub : Manifold3.circleSet (D.curve i) ∪ Manifold3.circleSet (D.curve 2) ⊆ circleUnion D :=
    union_subset (subset_iUnion (fun j => Manifold3.circleSet (D.curve j)) i)
      (subset_iUnion (fun j => Manifold3.circleSet (D.curve j)) 2)
  have key := oldMap_mem_connectedComponentIn hc ((hclosed i).union (hclosed 2))
    (hdis.mono_right (hsub.trans subset_union_left))
    ((T.isTorusSystem.isClosed_range i).union (T.isTorusSystem.isClosed_range 2))
    (disjoint_right.2 ?_) (isPreconnected_compl_thinTriple h hi)
    (connectedComponentIn_mono _ (compl_subset_compl.2 hsub) hm)
    ((curve_notMem_coord_source hdis).2 m)
    (mem_newMap_source_crossNbhd hc (crossNbhd_mono (by norm_num) (T.markDiscs_subset hmark))).1 ?_
  · rw [image_union, image_union, union_union_union_comm] at key
    have e := fun j => circleSet_modelMultiDiagram hc hdis T.isTorusSystem j
    simp only [show ∀ j, Manifold3.circleSet (fun _ : Fin 1 => T.circle j) = range (T.circle j) from
      fun j => iUnion_const _] at e
    rwa [← e, ← e] at key
  · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [T.isTorusSystem.notMem i t, T.isTorusSystem.notMem 2 t]
  · rintro (h | h)
    exacts [disjoint_left.1 (T.markDiscs_disjoint i) hmark h,
      disjoint_left.1 (T.markDiscs_disjoint 2) hmark h]

end FurtherProofs.NeckTriangles

end
