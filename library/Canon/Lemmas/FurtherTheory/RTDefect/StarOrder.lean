/-
The order of the neighbours of a vertex on a surface.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.FurtherTheory.RTDefect.SuspendedCircle

/-!
# The neighbours of a vertex in their order

The link of a vertex of a surface is a circle, whose order is that of the triangles at the vertex.

## Main results

* `DefectTQFT.StratifiedComplex.CyclicOrder.exists_star`: the list of the neighbours, in either
  order, from one of them on.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u}

/-- The vertices of a circle in their order, from one of them on. -/
theorem CyclicOrder.exists_list {T : StratifiedComplex L 2} (C : CyclicOrder T)
    {R : ℕ → ℕ → Prop} (hR : ∀ i, R (C.vertex i) (C.vertex (i + 1))) {a b : ℕ}
    (ha : a ∈ T.vertices) (hb : b ∈ T.vertices) (hab : a ≠ b) :
    ∃ l : List ℕ, [a, b].Sublist l ∧ l.Nodup ∧ (∀ u, u ∈ l ↔ u ∈ T.vertices) ∧
      Cycle.Chain R (l : Cycle ℕ) := by
  have hex {u : ℕ} (hu : u ∈ T.vertices) : ∃ i, C.vertex i = u := by
    obtain ⟨i, -, h | h⟩ := (C.isSome_label {u}).1 hu
    · exact ⟨i, (singleton_injective h).symm⟩
    · exact ⟨i, mem_singleton.1 (h ▸ mem_insert_self _ _)⟩
  obtain ⟨i, rfl⟩ := hex ha
  obtain ⟨N, hN⟩ : ∃ N, C.size = N + 1 := ⟨C.size - 1, by have := C.size_pos; omega⟩
  have hmem (u : ℕ) : u ∈ (List.range (N + 1)).map (fun j => C.vertex (i + j)) ↔
      u ∈ T.vertices := by
    rw [List.mem_map]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact C.vertex_mem _
    · intro hu
      obtain ⟨j, rfl⟩ := hex hu
      refine ⟨(j + N * i) % (N + 1), List.mem_range.2 (Nat.mod_lt _ N.succ_pos),
        C.vertex_eq_iff.2 ?_⟩
      rw [hN, Nat.add_mod_mod, show i + (j + N * i) = j + (N + 1) * i by ring,
        Nat.add_mul_mod_self_left]
  refine ⟨_, ?_, ?_, hmem, ?_⟩
  · have h := (hmem b).2 hb
    rw [List.range_succ_eq_map, List.map_cons, List.mem_cons] at h
    rw [List.range_succ_eq_map, List.map_cons]
    exact (List.singleton_sublist.2 (h.resolve_left hab.symm)).cons_cons _
  · refine List.nodup_range.map_on fun x hx y hy h => ?_
    rw [List.mem_range] at hx hy
    have h := C.vertex_eq_iff.1 h
    rw [hN] at h
    have h := Nat.ModEq.add_left_cancel' i h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  · rw [← Cycle.map_coe, Cycle.chain_map, Cycle.chain_range_succ]
    refine ⟨?_, fun j _ => hR _⟩
    have h := hR (i + N)
    rwa [show i + N + 1 = i + 0 + C.size by omega, C.periodic] at h

/-- The triangles at a vertex in the positive order. -/
theorem CyclicOrder.triangle {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))
    (i : ℕ) : {v, C.vertex i, C.vertex (i + 1)} ∈ S.faces ∧
      S.orient {v, C.vertex i, C.vertex (i + 1)} * shuffleSign {v} {C.vertex i} *
        shuffleSign {v, C.vertex i} {C.vertex (i + 1)} = 1 := by
  obtain ⟨hv, -, hf⟩ := mem_faces_link.1 (C.edge_mem i)
  refine ⟨hf, ?_⟩
  have ho := C.orient_edge i
  rw [orient_link (C.isTop_edge i)] at ho
  have hne := C.vertex_ne_succ i
  simp only [mem_insert, mem_singleton, not_or] at hv
  have hs := FurtherTheory.RTDefect.shuffleSign_listing hv.1 hv.2 hne
  have hu : (if C.vertex i < C.vertex (i + 1) then 1 else -1 : ℤˣ) =
      shuffleSign {C.vertex i} {C.vertex (i + 1)} := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [shuffleSign, filter_singleton, h, h.not_gt]
    · simp [shuffleSign, filter_singleton, h, h.not_gt]
  rw [hu, ← hs] at ho
  revert ho
  generalize S.orient _ = x
  generalize shuffleSign {C.vertex i, C.vertex (i + 1)} {v} = y
  generalize shuffleSign {v} {C.vertex i} = z
  generalize shuffleSign {v, C.vertex i} {C.vertex (i + 1)} = t
  revert x y z t
  decide

/-- The triangles at a vertex in the negative order. -/
theorem CyclicOrder.triangle_reverse {S : StratifiedComplex L 1} {v : ℕ}
    (C : CyclicOrder (S.link v)) (i : ℕ) :
    {v, C.reverse.vertex i, C.reverse.vertex (i + 1)} ∈ S.faces ∧
      S.orient {v, C.reverse.vertex i, C.reverse.vertex (i + 1)} *
        shuffleSign {v} {C.reverse.vertex i} *
        shuffleSign {v, C.reverse.vertex i} {C.reverse.vertex (i + 1)} = -1 := by
  obtain ⟨h, h'⟩ := C.triangle (C.backwards (i + 1))
  have hne := C.vertex_ne_succ (C.backwards (i + 1))
  rw [C.backwards_succ] at h h' hne
  change {v, C.vertex (C.backwards i), C.vertex (C.backwards (i + 1))} ∈ _ ∧
    S.orient {v, C.vertex (C.backwards i), C.vertex (C.backwards (i + 1))} *
      shuffleSign {v} {C.vertex (C.backwards i)} *
      shuffleSign {v, C.vertex (C.backwards i)} {C.vertex (C.backwards (i + 1))} = -1
  have hv (j : ℕ) : v ≠ C.vertex j := fun e =>
    (mem_faces_link.1 (C.vertex_mem j)).1 (mem_singleton.2 e)
  have h₁ := FurtherTheory.RTDefect.shuffleSign_listing (hv _) (hv _) hne
  have h₂ := FurtherTheory.RTDefect.shuffleSign_listing (hv _) (hv _) hne.symm
  rw [pair_comm, shuffleSign_singleton_swap hne.symm] at h₂
  rw [pair_comm (C.vertex (C.backwards i))]
  refine ⟨h, ?_⟩
  revert h' h₁ h₂
  generalize S.orient _ = x
  generalize shuffleSign {C.vertex _, C.vertex _} {v} = y
  generalize shuffleSign {v} {C.vertex (C.backwards i)} = a
  generalize shuffleSign {v} {C.vertex (C.backwards (i + 1))} = b
  generalize shuffleSign {v, C.vertex (C.backwards i)} _ = c
  generalize shuffleSign {v, C.vertex (C.backwards (i + 1))} _ = d
  generalize shuffleSign {C.vertex (C.backwards (i + 1))} _ = e
  revert x y a b c d e
  decide

/-- The neighbours of a vertex whose link is a circle, in either order, from one of them on. -/
theorem CyclicOrder.exists_star {S : StratifiedComplex L 1} {v a b : ℕ}
    (C : CyclicOrder (S.link v)) (ha : a ∈ (S.link v).vertices) (hb : b ∈ (S.link v).vertices)
    (hab : a ≠ b) (ε : ℤˣ) :
    ∃ star : List ℕ, [a, b].Sublist star ∧ star.Nodup ∧
      (∀ u, u ∈ star ↔ u ≠ v ∧ {v, u} ∈ S.faces) ∧
      Cycle.Chain (fun u w => {v, u, w} ∈ S.faces ∧
        S.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = ε)
        (star : Cycle ℕ) := by
  have hl (u : ℕ) : u ∈ (S.link v).vertices ↔ u ≠ v ∧ {v, u} ∈ S.faces :=
    mem_faces_link.trans (by simp [eq_comm])
  simp only [← hl]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact C.exists_list C.triangle ha hb hab
  · exact C.reverse.exists_list C.triangle_reverse ha hb hab

end DefectTQFT.StratifiedComplex

end
