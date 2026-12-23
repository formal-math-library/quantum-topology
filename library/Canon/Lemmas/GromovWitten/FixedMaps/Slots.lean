/-
The special points at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly

/-!
# The special points at a vertex

Every end of a cover and every marked point is listed once, at its vertex.

## Main results

* `GromovWitten.FixedMaps.mem_slots`, `GromovWitten.FixedMaps.nodup_slots`.
* `GromovWitten.FixedMaps.exists_slotVertex_eq`: a cover ends at every vertex, if there is a cover.
-/

open Function Set GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {v : Fin a ⊕ Fin b}

@[simp]
theorem mem_slots {x : Fin e × Bool ⊕ Fin (h + n)} : x ∈ slots Γ m v ↔ slotVertex Γ m x = v := by
  rw [slots, List.mem_filter, decide_eq_true_iff, and_iff_right_iff_imp]
  intro _
  rcases x with ⟨k, s⟩ | y
  · cases s <;> simp
  · induction y using Fin.addCases <;> simp

theorem nodup_slots : (slots Γ m v).Nodup := by
  refine List.Nodup.filter _ (List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩)
  · exact (List.nodup_finRange h).map fun i j hij =>
      Fin.castAdd_injective _ _ (Sum.inr_injective hij)
  · refine List.Nodup.map Sum.inl_injective (List.nodup_flatMap.2 ⟨fun k _ => by simp, ?_⟩)
    refine (List.nodup_finRange e).imp fun {k l} hkl x hx hx' => hkl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> simpa using hx'
  · intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, hj⟩ := hx'
    cases hj
  · exact (List.nodup_finRange n).map fun i j hij =>
      Fin.natAdd_injective _ _ (Sum.inr_injective hij)
  · intro x hx hx'
    simp only [List.mem_map, List.mem_append] at hx hx'
    obtain ⟨i, -, rfl⟩ := hx'
    rcases hx with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · exact absurd (congrArg Fin.val (Sum.inr_injective hj)) (by simp; omega)
    · cases hj

/-- If there is a cover, then a cover ends at every vertex, as the graph is connected. -/
theorem exists_slotVertex_eq (k : Fin e) (v : Fin a ⊕ Fin b) :
    ∃ s, slotVertex Γ m (.inl s) = v := by
  obtain ⟨w, hw⟩ : ∃ w, v ≠ w := by
    by_contra! h
    exact absurd ((h (.inl (Γ.ends k).1)).symm.trans (h (.inr (Γ.ends k).2))) Sum.inl_ne_inr
  obtain ⟨p⟩ := Γ.connected.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ =>
    obtain ⟨-, ⟨l, rfl, -⟩ | ⟨l, -, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    exacts [⟨(l, false), rfl⟩, ⟨(l, true), rfl⟩]

/-- The index of an end of a cover or a marked point at its vertex. -/
theorem exists_getElem?_slots (x : Fin e × Bool ⊕ Fin (h + n)) :
    ∃ y < (slots Γ m (slotVertex Γ m x)).length, (slots Γ m (slotVertex Γ m x))[y]? = some x := by
  obtain ⟨y, hy, h⟩ := List.mem_iff_getElem.1 (mem_slots.2 (rfl : slotVertex Γ m x = _))
  exact ⟨y, hy, List.getElem?_eq_some_iff.2 ⟨hy, h⟩⟩

/-- What is listed at a vertex lies there. -/
theorem slotVertex_of_getElem? {x : Fin e × Bool ⊕ Fin (h + n)} {y : ℕ}
    (hy : (slots Γ m v)[y]? = some x) : slotVertex Γ m x = v :=
  mem_slots.1 (List.mem_of_getElem? hy)

/-- The end `false` of a cover lies at a vertex over `0`, the end `true` at one over `∞`. -/
theorem isRight_slotVertex (s : Fin e × Bool) : (slotVertex Γ m (.inl s)).isRight = s.2 := by
  obtain ⟨k, s⟩ := s
  cases s <;> rfl

end GromovWitten.FixedMaps
