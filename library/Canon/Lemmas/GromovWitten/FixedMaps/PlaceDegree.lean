/-
The degrees of the covers that end at a vertex of a numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Slots

/-!
# The degrees of the covers at a vertex

## Main definitions

* `GromovWitten.FixedMaps.placeDegree`: the degrees of the covers that end at a vertex.

## Main results

* `GromovWitten.FixedMaps.sum_placeDegree`
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- The degree of the cover that ends at the vertex `v` in the place `i`. -/
def placeDegree (v : Fin a ⊕ Fin b) (i : ℕ) : ℕ :=
  match (slots Γ ![] v)[i]? with
  | some (.inl s) => Γ.degree s.1
  | _ => 1

variable {Γ} {v : Fin a ⊕ Fin b} {m : ℕ}

theorem placeDegree_pos (i : ℕ) : 0 < placeDegree Γ v i := by
  rw [placeDegree]
  split
  · exact Γ.degree_pos _
  · exact one_pos

theorem placeDegree_dvd (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m) (i : ℕ) : placeDegree Γ v i ∣ m := by
  rw [placeDegree]
  split
  · exact hΓ _
  · exact one_dvd _

/-- The sum of the degrees of the covers that end at a vertex. -/
theorem sum_placeDegree : ∑ i ∈ range (slots Γ ![] v).length, (placeDegree Γ v i + 1) =
    ∑ k with .inl (Γ.ends k).1 = v ∨ .inr (Γ.ends k).2 = v, ((Γ.degree k : ℕ) + 1) := by
  classical
  let D : Fin e × Bool ⊕ Fin (0 + 0) → ℕ := Sum.elim (fun s => Γ.degree s.1 + 1) fun _ => 0
  have h1 : ∑ i ∈ range (slots Γ ![] v).length, (placeDegree Γ v i + 1) =
      ((slots Γ ![] v).map D).sum := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => placeDegree Γ v i + 1), ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h _ => ?_
    have hi : i < (slots Γ ![] v).length := by simpa using h
    rw [List.getElem_ofFn, List.getElem_map, placeDegree, List.getElem?_eq_getElem hi]
    rcases (slots Γ ![] v)[i] with s | s
    · rfl
    · exact s.elim0
  rw [h1, ← List.sum_toFinset D nodup_slots]
  have h2 : (slots Γ ![] v).toFinset = univ.filter fun x => slotVertex Γ ![] x = v := by
    ext x
    rw [List.mem_toFinset, mem_filter, and_iff_right (mem_univ x)]
    exact mem_slots
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [h2, sum_filter, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [univ_eq_empty, sum_empty, add_zero, Fintype.sum_bool]
  refine sum_congr rfl fun k _ => ?_
  simp only [slotVertex, Sum.elim_inl, Bool.false_eq_true, if_true, if_false]
  rcases v with v | v <;> simp [add_comm]

/-- A cover ends at every vertex. -/
theorem length_slots_pos (hd : 0 < d) : 0 < (slots Γ ![] v).length := by
  obtain ⟨k⟩ : Nonempty (Fin e) := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hd.ne' (Γ.degree_sum.symm.trans (by simp))
  obtain ⟨s, hs⟩ := exists_slotVertex_eq (Γ := Γ) (m := ![]) k v
  exact List.length_pos_of_mem (mem_slots.2 hs)

end GromovWitten.FixedMaps
