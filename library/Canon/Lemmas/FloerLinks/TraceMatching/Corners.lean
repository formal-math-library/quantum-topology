/-
The corners of crossings drawn apart.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FoamCategories.Lasagna.Placement

/-!
# Corners

When the crossings of a diagram are drawn apart no point lies on segments of two crossings, and
the corners of the crossings lie on the plain segments.

## Main results

* `FloerLinks.TraceMatching.crossing_eq_of_mem`: crossings share no point.
* `FloerLinks.TraceMatching.tail_head_mem_plainSupport`: corners are plain points.
-/

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

variable {D : DrawnDiagram}

/-- A point of a segment in no crossing that lies on a crossing segment is an end of both. -/
theorem mem_ends_of_isPlain {e f : Fin D.numEdges} (he : D.IsPlain e) (hf : ¬ D.IsPlain f)
    {z : ℝ × ℝ} (hze : z ∈ segment ℝ (D.tail e) (D.head e))
    (hzf : z ∈ segment ℝ (D.tail f) (D.head f)) : z = D.tail f ∨ z = D.head f :=
  (D.meet e f (fun h => hf (h ▸ he)) (fun c => ⟨fun h => (he c).1 h.1, fun h => (he c).2 h.2⟩)
    ⟨hze, hzf⟩).2

/-- The segments of a crossing are not plain. -/
theorem not_isPlain {f : Fin D.numEdges} {c : Fin D.numCrossings}
    (hf : f = D.overEdge c ∨ f = D.underEdge c) : ¬ D.IsPlain f := fun h =>
  hf.elim (fun e => (h c).1 e.symm) fun e => (h c).2 e.symm

/-- A point on segments of two crossings drawn apart belongs to one crossing. -/
theorem crossing_eq_of_mem (hD : CrossingsApart D) {c c' : Fin D.numCrossings}
    {f f' : Fin D.numEdges} (hf : f = D.overEdge c ∨ f = D.underEdge c)
    (hf' : f' = D.overEdge c' ∨ f' = D.underEdge c') {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (D.tail f) (D.head f)) (hz' : z ∈ segment ℝ (D.tail f') (D.head f')) :
    c = c' := by
  by_contra hne
  have hff : f ≠ f' := by
    rintro rfl
    rcases hf with rfl | rfl <;> rcases hf' with h | h
    · exact hne (Sum.inl.inj (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c') h))
    · exact Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c') h)
    · exact Sum.inr_ne_inl (D.crossing_injective (a₁ := .inr c) (a₂ := .inl c') h)
    · exact hne (Sum.inr.inj (D.crossing_injective (a₁ := .inr c) (a₂ := .inr c') h))
  have hno : ∀ d, ¬(D.overEdge d = f ∧ D.underEdge d = f') ∧
      ¬(D.overEdge d = f' ∧ D.underEdge d = f) := by
    intro d
    have key : ∀ {x : Fin D.numEdges} {e : Fin D.numCrossings},
        (x = D.overEdge e ∨ x = D.underEdge e) → (D.overEdge d = x ∨ D.underEdge d = x) → d = e := by
      rintro x e (rfl | rfl) (h | h)
      · exact Sum.inl.inj (D.crossing_injective (a₁ := .inl d) (a₂ := .inl e) h)
      · exact absurd (D.crossing_injective (a₁ := .inr d) (a₂ := .inl e) h) Sum.inr_ne_inl
      · exact absurd (D.crossing_injective (a₁ := .inl d) (a₂ := .inr e) h) Sum.inl_ne_inr
      · exact Sum.inr.inj (D.crossing_injective (a₁ := .inr d) (a₂ := .inr e) h)
    exact ⟨fun h => hne ((key hf (.inl h.1)).symm.trans (key hf' (.inr h.2))),
      fun h => hne ((key hf (.inr h.2)).symm.trans (key hf' (.inl h.1)))⟩
  have happ : ∀ {x y : Fin D.numEdges}, D.tail y = D.head x → ¬ D.IsPlain x → ¬ D.IsPlain y →
      False := fun h hx hy => (hD _ _ h).elim hx hy
  have hn := not_isPlain hf
  have hn' := not_isPlain hf'
  obtain ⟨h, h'⟩ := D.meet f f' hff hno ⟨hz, hz'⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev f
    exact hff ((D.existsUnique_next q).unique hq.symm ((h'.symm.trans h).trans hq.symm))
  · exact happ (h.symm.trans h') hn' hn
  · exact happ (h'.symm.trans h) hn hn'
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next f
    exact hff ((D.existsUnique_prev q).unique hq.symm ((h'.symm.trans h).trans hq.symm))

/-- The corners of crossings drawn apart lie on plain segments. -/
theorem tail_head_mem_plainSupport (hD : CrossingsApart D) {c : Fin D.numCrossings}
    {f : Fin D.numEdges} (hf : f = D.overEdge c ∨ f = D.underEdge c) :
    D.tail f ∈ plainSupport D ∧ D.head f ∈ plainSupport D := by
  obtain ⟨q, hq, -⟩ := D.existsUnique_prev f
  obtain ⟨q', hq', -⟩ := D.existsUnique_next f
  refine ⟨mem_iUnion₂.2 ⟨q, (hD q f hq.symm).resolve_right (not_isPlain hf), hq ▸ right_mem_segment ℝ _ _⟩,
    mem_iUnion₂.2 ⟨q', (hD f q' hq').resolve_left (not_isPlain hf), hq' ▸ left_mem_segment ℝ _ _⟩⟩

end FloerLinks.TraceMatching
