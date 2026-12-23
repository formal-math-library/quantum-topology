/-
The marked points of a diagram lie on its resolutions.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders

/-!
# Marked points and resolutions

An isotopy between uncoloured diagrams follows their resolutions.  The marked points, those of the
segments in no crossing and the corners of the crossings, lie on every resolution.

* `Supplements.exists_matched`: choices after a renumbering of the crossings.
* `Supplements.markedSupport_subset_webSupport`: the marked points lie on every resolution.
-/

open GlFoam FoamCat FloerLinks.TraceMatching

namespace Supplements

variable {D D' : DrawnDiagram}

/-- Every choice for a diagram has the same choice for one with the crossings renumbered. -/
theorem exists_matched (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : D.State) :
    ∃ r' : D'.State, ∀ c, (r c : ℕ) = r' (σ c) := by
  refine ⟨fun c' => ⟨r (σ.symm c'), ?_⟩, fun c =>
    congrArg (fun d => (r d : ℕ)) (σ.symm_apply_apply c).symm⟩
  have := (r (σ.symm c')).2
  simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _] at this
  simpa only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD' _] using this

/-- The marked points lie on every resolution. -/
theorem markedSupport_subset_webSupport (hD : D.IsUncoloured) (r : D.State) :
    markedSupport D ⊆ webSupport (D.resolution r) := by
  intro x hx
  rw [mem_webSupport_resolution_iff]
  by_cases hp : x ∈ plainSupport D
  · exact .inl hp
  obtain ⟨e, rfl⟩ := hx.resolve_right hp
  have he : ¬D.IsPlain e := fun h => hp (Set.mem_biUnion (show e ∈ {e | D.IsPlain e} from h)
    (left_mem_segment ℝ _ _))
  obtain ⟨c, hc⟩ : ∃ c, D.overEdge c = e ∨ D.underEdge c = e := by
    by_contra! h
    exact he h
  refine .inr ⟨c, ?_⟩
  obtain ⟨k, hk, hkx⟩ := D.exists_corner c (x := D.tail e) (by
    rcases hc with rfl | rfl <;> simp)
  have hrail : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 → rail D c i ⊆ ladder D r c :=
    fun i hi => rail_subset_ladder (by
      rw [pieceThickness_inr hD]
      rcases hi with rfl | rfl | rfl | rfl <;> simp [ladderLabel])
  rw [← hkx]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    revert hk
    fin_cases k <;> decide
  exacts [hrail 0 (by simp) (left_mem_segment ℝ _ _), hrail 1 (by simp) (left_mem_segment ℝ _ _),
    hrail 6 (by simp) (right_mem_segment ℝ _ _), hrail 7 (by simp) (right_mem_segment ℝ _ _)]

end Supplements
