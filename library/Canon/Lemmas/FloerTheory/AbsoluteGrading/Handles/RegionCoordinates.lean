/-
Coordinate discs next to the basepoints of a pointed Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.Model

/-!
# Coordinate discs next to a basepoint

## Main result

* `FloerTheory.AbsoluteGrading.exists_regionCoordinates`: a disc next to the basepoint.
-/

open Set Metric FloerAnalysis FloerAnalysis.Stab

namespace FloerTheory.AbsoluteGrading

/-- A coordinate disc next to the basepoint, off the circles and the basepoints. -/
theorem exists_regionCoordinates (E : PointedDiagram) (m : Fin E.k) :
    ∃ c : BoundaryCoordinates E.Surface 1, (c.coord 0).target = ball 0 4 ∧
      Disjoint (c.coord 0).source
        (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w) ∧
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m) := by
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  set U : Set E.Surface := ⋃ j, range (E.lower j) ∪ range (E.upper j) with hU
  have hUopen : IsOpen Uᶜ := (isClosed_iUnion_of_finite fun j =>
    (E.isClosed_circles j).1.union (E.isClosed_circles j).2).isOpen_compl
  have hw : E.w m ∈ connectedComponentIn Uᶜ (E.w m) :=
    mem_connectedComponentIn fun h => E.w_notMem m (iUnion_union_distrib _ _ ▸ h)
  obtain ⟨p, hp⟩ : (connectedComponentIn Uᶜ (E.w m) \ range E.w).Nonempty := by
    obtain ⟨e, he, het, hes⟩ := exists_coordinates (hUopen.connectedComponentIn.sdiff
      ((finite_range E.w).subset sdiff_subset).isClosed) (show E.w m ∈
        connectedComponentIn Uᶜ (E.w m) \ (range E.w \ {E.w m}) from ⟨hw, fun h => h.2 rfl⟩)
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ ball (0 : ℂ) 4, v ≠ e.coord 0 (E.w m) := by
      by_cases h : e.coord 0 (E.w m) = 0
      · exact ⟨1, by norm_num [mem_ball_iff_norm], h ▸ one_ne_zero⟩
      · exact ⟨0, mem_ball_self four_pos, Ne.symm h⟩
    refine ⟨(e.coord 0).symm v, (hes ((e.coord 0).map_target (het ▸ hv))).1, fun h => ?_⟩
    have hv' := (e.coord 0).right_inv (show v ∈ (e.coord 0).target from het ▸ hv)
    exact (hes ((e.coord 0).map_target (het ▸ hv))).2
      ⟨h, fun h' => hne (hv'.symm.trans (congrArg _ h'))⟩
  obtain ⟨c, hcp, hct, hcR⟩ := exists_coordinates
    (hUopen.connectedComponentIn.sdiff (finite_range E.w).isClosed) hp
  exact ⟨c, hct, disjoint_left.2 fun z hz h => h.elim
      (fun h => connectedComponentIn_subset _ _ (hcR hz).1 (hU ▸ iUnion_union_distrib _ _ ▸ h))
      (hcR hz).2, hcp.symm ▸ hp.1⟩

end FloerTheory.AbsoluteGrading
