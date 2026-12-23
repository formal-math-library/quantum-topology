/-
Oriented closures of upward oriented tangles with matched ends.
-/
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureLink
import Canon.Lemmas.FurtherTheory.TangleClosure.Straight

/-!
# Every upward oriented tangle with matched ends has an oriented closure diagram

After an isotopy fixing the boundary the arcs glue, each in its direction, and with the closed
components they form an oriented closure, which has a diagram on the annulus.

## Main results

* `FurtherTheory.TangleClosure.isClosureDiagram_of_oriented`: forgetting the orientation.
* `FurtherTheory.TangleClosure.exists_isOrientedClosureDiagram`: the oriented closure diagram.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi

variable {n c : ℕ} {T : BalancedTangle n c}

/-- A tangle carried by an isotopy fixing the boundary is isotopic to it relative to the
boundary. -/
theorem isotopicRelBoundary_of_isCarriedRelBoundary {T' : BalancedTangle n c}
    (h : T.IsCarriedRelBoundary T') : T.IsotopicRelBoundary T' := by
  obtain ⟨H, ⟨h1, h2, h3, h4⟩, ha, hc⟩ := h
  refine ⟨H, h1, h2, h3, h4, ?_⟩
  simp only [BalancedTangle.carrier, image_union, image_iUnion, image_image, ← range_comp]
  congr 1
  · exact iUnion_congr fun i => image_congr fun t ht => (ha i t ht).symm
  · exact iUnion_congr fun j => congrArg range (funext fun t => (hc j t).symm)

/-- Under the gluing map the circles of an upward oriented tangle stay off its arcs. -/
theorem closureMap_circle_notMem (hT : T.IsUpwardOriented) (j : Fin c) (t : ℝ) :
    closureMap (T.circle j t) ∉ closureMap '' ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := by
  intro h
  obtain ⟨p, hp, hpe⟩ := h
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
  have hc := T.circle_mem_openCylinder j t
  obtain ⟨hz, k, hk⟩ :=
    (closureMap_eq_iff (T.norm_arc_lt i hs) (mem_ball_zero_iff.1 hc.1)).1 hpe
  have hh : (T.arc i s).2 ∈ Icc (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp [(hT i).1]
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp [(hT i).2]
    · exact Ioo_subset_Icc_self (T.arc_mem_openCylinder i s ⟨hs0, hs1⟩).2
  have h1 : (k : ℝ) < 1 := by linarith [hh.2, hc.2.1]
  have h2 : (-1 : ℝ) < k := by linarith [hh.1, hc.2.2]
  obtain rfl : k = 0 := by
    have a : k < 1 := by exact_mod_cast h1
    have b : -1 < k := by exact_mod_cast h2
    omega
  exact T.arc_ne_circle i j s hs t (Prod.ext hz (by simpa using hk))

/-- An oriented closure diagram is a closure diagram. -/
theorem isClosureDiagram_of_oriented {A : Diagram.AnnularPD} {o : A.toPD.Orientation}
    (h : T.IsOrientedClosureDiagram A o) : T.IsClosureDiagram A := by
  obtain ⟨m, L, ⟨T', hrel, hcar, -, -⟩, hA⟩ := h
  exact ⟨m, L, o, ⟨T', isotopicRelBoundary_of_isCarriedRelBoundary hrel, hcar⟩, hA⟩

/-- **Every upward oriented tangle with matched ends has an oriented closure with a diagram on
the annulus.** -/
theorem exists_isOrientedClosureDiagram (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), T.IsOrientedClosureDiagram A o := by
  obtain ⟨T', hrel, hT', hfix, hvert⟩ := exists_straight_ends_carried T hT
  obtain ⟨D, hD⟩ :=
    exists_closingData_carrier hT' hvert (hasMatchedEnds_of_ends_eq hT hP hfix)
  have hdisj : ∀ j t, closureMap (T'.circle j t) ∉ closureMap '' D.strandFamily.carrier 0 := by
    intro j t
    rw [D.image_carrier_zero, hD]
    exact closureMap_circle_notMem hT' j t
  obtain ⟨m, L, hL, hLc, hcomp⟩ := exists_link_components D.strandFamily hdisj
  obtain ⟨A, o, hA⟩ := Diagram.AnnularPD.exists_isDiagramOf L hL
  refine ⟨A, o, m, L, ⟨T', hrel, ?_, runsAlong_arc hT' hD hdisj hcomp,
    runsAlong_circle hdisj hcomp⟩, hA⟩
  rw [hLc, D.image_carrier_zero, hD, ← image_union]
  rfl

end TangleClosure

end FurtherTheory
