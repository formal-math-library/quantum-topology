/-
Sides and singular edges of Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovCorners

/-!
# The balance of a foam at a point

At every point of a foam as many oriented triangles run in as out.  The two sides along a regular
edge cancel, and the three sides along a singular edge run the same way.  So in a closed foam a
singular edge starts wherever one ends, and at a vertex of a boundary web one singular edge ends or
starts.  The same count holds for the triangles of some facets.

## Main results

* `KhovanovFoam.IsComplex.balance`: the count.
* `KhovanovFoam.IsComplex.exists_next`: the singular edges of a closed foam go on.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

/-- No other side runs along the edge of a side on the boundary. -/
theorem eq_of_isBoundary {s s' : Fin T × Fin 3} (h : IsBoundary vertex s)
    (he : edge vertex s' = edge vertex s) : s' = s :=
  Finset.card_le_one.1 h.le _ (by simp [sidesAlong, he]) _ (by simp [sidesAlong])

namespace IsComplex

variable (h : IsComplex vertex)
include h

open Classical in
/-- Regular edges are balanced. -/
theorem card_regular {C : Fin T → Prop} [DecidablePred C]
    (hC : ∀ s s', edge vertex s' = edge vertex s →
      Triangulation.IsRegular vertex s → (C s'.1 ↔ C s.1)) (v : (ℝ × ℝ) × ℝ) :
    (Finset.univ.filter fun s =>
        (tail vertex s = v ∧ C s.1) ∧ Triangulation.IsRegular vertex s).card =
      (Finset.univ.filter fun s =>
        (head vertex s = v ∧ C s.1) ∧ Triangulation.IsRegular vertex s).card := by
  have hreg : ∀ s, Triangulation.IsRegular vertex s →
      Triangulation.IsRegular vertex (opposite vertex s) := fun s hs =>
    (isRegular_congr (opposite_spec hs).2.1).2 hs
  refine Finset.card_nbij' (opposite vertex) (opposite vertex) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_) fun s hs => ?_ <;>
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  · exact ⟨⟨(h.head_opposite hs.2).trans hs.1.1, (hC _ _ (opposite_spec hs.2).2.1 hs.2).2 hs.1.2⟩,
      hreg s hs.2⟩
  · exact ⟨⟨(h.tail_opposite hs.2).trans hs.1.1, (hC _ _ (opposite_spec hs.2).2.1 hs.2).2 hs.1.2⟩,
      hreg s hs.2⟩
  · exact opposite_opposite hs.2
  · exact opposite_opposite hs.2

open Classical in
/-- **Balance.**  At every point of a foam as many sides of the triangles in `C` start as end along
the boundary and singular edges, if `C` does not change across regular edges. -/
theorem balance {C : Fin T → Prop} [DecidablePred C]
    (hC : ∀ s s', edge vertex s' = edge vertex s →
      Triangulation.IsRegular vertex s → (C s'.1 ↔ C s.1)) (v : (ℝ × ℝ) × ℝ) :
    (Finset.univ.filter fun s => (tail vertex s = v ∧ C s.1) ∧ IsBoundary vertex s).card +
        (Finset.univ.filter fun s => (tail vertex s = v ∧ C s.1) ∧ IsBinding vertex s).card =
      (Finset.univ.filter fun s => (head vertex s = v ∧ C s.1) ∧ IsBoundary vertex s).card +
        (Finset.univ.filter fun s => (head vertex s = v ∧ C s.1) ∧ IsBinding vertex s).card := by
  have key : ∀ (P : Fin T × Fin 3 → Prop) [DecidablePred P], (Finset.univ.filter P).card =
      (Finset.univ.filter fun s => P s ∧ IsBoundary vertex s).card +
        (Finset.univ.filter fun s => P s ∧ Triangulation.IsRegular vertex s).card +
          (Finset.univ.filter fun s => P s ∧ IsBinding vertex s).card := fun P _ => by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun s => ?_)
      have h₁ := h.sides_le s
      have h₂ : 0 < (sidesAlong vertex s).card := Finset.card_pos.2 ⟨s, by simp [sidesAlong]⟩
      have h₃ : IsBoundary vertex s ∨ Triangulation.IsRegular vertex s ∨ IsBinding vertex s := by
        unfold IsBoundary Triangulation.IsRegular IsBinding
        omega
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · refine Finset.disjoint_left.2 fun s hs hs' => ?_
      have h₁ : (sidesAlong vertex s).card = 3 := (Finset.mem_filter.1 hs').2.2
      rcases Finset.mem_union.1 hs with hs | hs
      · have h₂ : (sidesAlong vertex s).card = 1 := (Finset.mem_filter.1 hs).2.2
        omega
      · have h₂ : (sidesAlong vertex s).card = 2 := (Finset.mem_filter.1 hs).2.2
        omega
    · refine Finset.disjoint_left.2 fun s hs hs' => ?_
      have h₁ : (sidesAlong vertex s).card = 1 := (Finset.mem_filter.1 hs).2.2
      have h₂ : (sidesAlong vertex s).card = 2 := (Finset.mem_filter.1 hs').2.2
      omega
  have h₁ : (Finset.univ.filter fun s => tail vertex s = v ∧ C s.1).card =
      (Finset.univ.filter fun s => head vertex s = v ∧ C s.1).card :=
    Finset.card_nbij' (fun s => (s.1, s.2 - 1)) (fun s => (s.1, s.2 + 1))
      (fun s hs => by
        rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, by rw [head, sub_add_cancel]; exact hs.2⟩)
      (fun s hs => by
        rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, hs.2⟩)
      (fun s _ => by simp) fun s _ => by simp
  rw [key (fun s => tail vertex s = v ∧ C s.1), key (fun s => head vertex s = v ∧ C s.1),
    h.card_regular hC] at h₁
  omega

open Classical in
/-- The sides in `C` that start where a singular edge does are those along this edge. -/
theorem card_singular_tail {s : Fin T × Fin 3} (hs : IsBinding vertex s)
    (C : Fin T → Prop) [DecidablePred C] :
    (Finset.univ.filter fun x =>
        (tail vertex x = tail vertex s ∧ C x.1) ∧ IsBinding vertex x).card =
      ((sidesAlong vertex s).filter fun x => C x.1).card := by
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx => ⟨?_, hx.1.2⟩, fun hx =>
    ⟨⟨h.singular_parallel s x hx.1 hs, hx.2⟩, (isBinding_congr hx.1).2 hs⟩⟩
  rw [edge, edge, hx.1.1, h.singular_out x s hx.2 hs hx.1.1]

open Classical in
/-- The sides in `C` that end where a singular edge does are those along this edge. -/
theorem card_singular_head {s : Fin T × Fin 3} (hs : IsBinding vertex s)
    (C : Fin T → Prop) [DecidablePred C] :
    (Finset.univ.filter fun x =>
        (head vertex x = head vertex s ∧ C x.1) ∧ IsBinding vertex x).card =
      ((sidesAlong vertex s).filter fun x => C x.1).card := by
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx => ⟨?_, hx.1.2⟩, fun hx =>
    ⟨⟨h.head_eq_of_isBinding hx.1 hs, hx.2⟩, (isBinding_congr hx.1).2 hs⟩⟩
  rw [edge, edge, hx.1.1, h.singular_in x s hx.2 hs hx.1.1]

open Classical in
/-- Where a singular edge starts and none ends, as many boundary sides end, less those that start,
as the singular edge has sides. -/
theorem card_tail_add {C : Fin T → Prop} [DecidablePred C]
    (hC : ∀ s s', edge vertex s' = edge vertex s →
      Triangulation.IsRegular vertex s → (C s'.1 ↔ C s.1)) {s : Fin T × Fin 3}
    (hs : IsBinding vertex s) (hno : ∀ s', IsBinding vertex s' → head vertex s' ≠ tail vertex s) :
    (Finset.univ.filter fun x =>
        (tail vertex x = tail vertex s ∧ C x.1) ∧ IsBoundary vertex x).card +
        ((sidesAlong vertex s).filter fun x => C x.1).card =
      (Finset.univ.filter fun x =>
        (head vertex x = tail vertex s ∧ C x.1) ∧ IsBoundary vertex x).card := by
  have := h.balance hC (tail vertex s)
  rwa [h.card_singular_tail hs, Finset.filter_false_of_mem (p := fun x =>
    (head vertex x = tail vertex s ∧ C x.1) ∧ IsBinding vertex x) fun x _ hx => hno x hx.2 hx.1.1,
    Finset.card_empty, add_zero] at this

open Classical in
/-- Where a singular edge ends and none starts, as many boundary sides start, less those that end,
as the singular edge has sides. -/
theorem card_head_add {C : Fin T → Prop} [DecidablePred C]
    (hC : ∀ s s', edge vertex s' = edge vertex s →
      Triangulation.IsRegular vertex s → (C s'.1 ↔ C s.1)) {s : Fin T × Fin 3}
    (hs : IsBinding vertex s) (hno : ∀ s', IsBinding vertex s' → tail vertex s' ≠ head vertex s) :
    (Finset.univ.filter fun x =>
        (head vertex x = head vertex s ∧ C x.1) ∧ IsBoundary vertex x).card +
        ((sidesAlong vertex s).filter fun x => C x.1).card =
      (Finset.univ.filter fun x =>
        (tail vertex x = head vertex s ∧ C x.1) ∧ IsBoundary vertex x).card := by
  have := h.balance hC (head vertex s)
  rwa [h.card_singular_head hs, Finset.filter_false_of_mem (p := fun x =>
    (tail vertex x = head vertex s ∧ C x.1) ∧ IsBinding vertex x) fun x _ hx => hno x hx.2 hx.1.1,
    Finset.card_empty, add_zero, eq_comm] at this

/-- In a closed foam a singular edge starts where one ends. -/
theorem exists_next (hc : ∀ s, ¬ IsBoundary vertex s) {s : Fin T × Fin 3}
    (hs : IsBinding vertex s) : ∃ s', IsBinding vertex s' ∧ tail vertex s' = head vertex s := by
  classical
  by_contra! hno
  have h₁ := h.card_head_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs hno
  obtain ⟨x, hx⟩ := Finset.card_pos.1 <| (Finset.card_pos.2 ⟨s, Finset.mem_filter.2
    ⟨by simp [sidesAlong], trivial⟩⟩).trans_le ((Nat.le_add_left _ _).trans h₁.le)
  exact hc x (Finset.mem_filter.1 hx).2.2

end IsComplex

end KhovanovFoam
