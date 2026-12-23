/-
The chains of a drawn diagram are the direct sum of their pieces of each degree.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# The grading of the chains

In every homological degree the chains of a drawn diagram are the direct sum of their pieces,
since this holds for the state space of every resolution.

## Main results

* `GlFoam.DrawnDiagram.isInternal_chainPart`: the chains are the direct sum of their pieces.
-/

namespace GlFoam.DrawnDiagram

set_option maxSynthPendingDepth 3

variable (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]

/-- The pieces of different degrees are independent. -/
theorem iSupIndep_chainPart (i : ℤ) : iSupIndep (D.chainPart N k i) := by
  refine iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun x hx hx' => funext fun r => ?_
  refine Submodule.disjoint_def.1 (iSupIndep_def.1 ((StateSpace.iSupIndep_part N k
    (D.resolution r.1)).comp (sub_left_injective (b := D.stateShift N r.1))) j) _
    (hx r trivial) ?_
  have h := Submodule.mem_map_of_mem (f := LinearMap.proj (R := k)
    (φ := fun r : {r : D.State // D.stateDegree r = i} => StateSpace N k (D.resolution r.1)) r) hx'
  simp only [Submodule.map_iSup] at h
  refine SetLike.le_def.1 (iSup₂_mono fun e _ => ?_) h
  rintro _ ⟨y, hy, rfl⟩
  exact hy r trivial

/-- The pieces together give all chains. -/
theorem iSup_chainPart (i : ℤ) : ⨆ j, D.chainPart N k i j = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun r _ => ?_
  have h := Submodule.mem_map_of_mem (f := LinearMap.single k
    (fun r : {r : D.State // D.stateDegree r = i} => StateSpace N k (D.resolution r.1)) r)
    ((StateSpace.iSup_part N k (D.resolution r.1)).ge (Submodule.mem_top (x := x r)))
  simp only [Submodule.map_iSup] at h
  refine (iSup_le fun e => ?_ : _ ≤ ⨆ j, D.chainPart N k i j) h
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.mem_iSup_of_mem (e + D.stateShift N r.1) fun r' _ => ?_
  rw [LinearMap.coe_single]
  rcases eq_or_ne r' r with rfl | hr
  · rw [Pi.single_eq_same]
    simpa only [add_sub_cancel_right, SetLike.mem_coe] using hy
  · rw [Pi.single_eq_of_ne hr]
    exact zero_mem _

/-- The chains of each homological degree are the direct sum of their pieces. -/
theorem isInternal_chainPart (i : ℤ) : DirectSum.IsInternal (D.chainPart N k i) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (D.iSupIndep_chainPart N k i)
    (D.iSup_chainPart N k i)

end GlFoam.DrawnDiagram
