import Canon.KhovanovRozansky.MarkedGraph
import Canon.Lemmas.KhovanovRozansky.DiscCurves

/-!
# One wide edge with four oriented edges to the boundary

The curves `DiscCurves.axis` and `DiscCurves.fourEdges` form a marked graph in the disc, whose
marks are the four ends on the boundary circle.
-/

namespace KhovanovRozansky

open Set DiscCurves

/-- A wide edge on the imaginary axis, with two oriented edges arriving at its lower end from the
boundary circle and two leaving its upper end for it, forms a marked graph in the disc. -/
theorem exists_markedGraph_fourEdges :
    ∃ Γ : MarkedGraph 1 4 0, Γ.wide = (fun _ => axis) ∧ Γ.edge = fourEdges := by
  classical
  have hne : ∀ (k : unitInterval) (i : Fin 4) (t : unitInterval),
      fourEdges i t ∈ Metric.sphere (0 : ℂ) 1 → axis k ≠ fourEdges i t := by
    intro k i t ht h
    have h1 := axis_mem_ball k
    rw [h, mem_ball_zero_iff] at h1
    exact h1.ne (mem_sphere_zero_iff_norm.1 ht)
  refine ⟨{
    wide := fun _ => axis
    edge := fourEdges
    loop := fun j => j.elim0
    marks := {fourEdges 0 1, fourEdges 1 1, fourEdges 2 0, fourEdges 3 0}
    wide_mem_ball := fun _ t => axis_mem_ball t
    loop_mem_ball := fun j => j.elim0
    edge_mem_ball := fourEdges_mem_ball
    edge_zero := fun i => (fourEdges_zero i).imp id fun h => ⟨0, h⟩
    edge_one := fun i => (fourEdges_one i).imp id fun h => ⟨0, h⟩
    wide_injective := fun _ _ _ _ h => ⟨Subsingleton.elim _ _, axis_injective h⟩
    loop_injective := fun j => j.elim0
    edge_injective := fun i i' s t h =>
      (fourEdges_injective i i' s t h).imp id fun ⟨t', h'⟩ => ⟨0, t', h'⟩
    edge_eq_wide := fun i s _ t h => fourEdges_eq_axis i s t h
    loop_ne_wide := fun j => j.elim0
    loop_ne_edge := fun j => j.elim0
    ncard_in := fun _ => ncard_fourEdges_one
    ncard_out := fun _ => ncard_fourEdges_zero
    marks_subset := ?_
    wide_notMem_marks := ?_
    boundary_mem_marks := ?_
    exists_mark := ?_ }, rfl, rfl⟩
  · intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact Or.inl (mem_iUnion.2 ⟨_, _, rfl⟩)
  · intro _ t
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact hne _ _ _ ((fourEdges_mem_sphere_iff _ _).2 (by simp))
  · intro i t ht
    rcases (fourEdges_mem_sphere_iff i t).1 ht with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simp
  · intro i h0 h1
    have : (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by fin_cases i <;> simp
    rcases this with h | h
    · exact absurd ((fourEdges_mem_sphere_iff i 1).2 (Or.inl ⟨h, rfl⟩)) h1
    · exact absurd ((fourEdges_mem_sphere_iff i 0).2 (Or.inr ⟨h, rfl⟩)) h0

end KhovanovRozansky
