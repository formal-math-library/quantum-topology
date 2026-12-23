/-
The steps of a path from one visit to the next.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEntries

/-!
# The steps of a path from one visit to the next

Where a path comes to the middle of an edge it goes from one visit to the next, and only there it
may step sideways.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_infix_iff`
-/

open CombinatorialMapB LatticeConjectures

universe u

namespace FurtherTheorems.WalkerWang

/-- The pairs of neighbours in a list that begins with iterates: only the last of them can go on to
a value `u` that the others do not take. -/
theorem exists_infix_iterate_append {α : Type*} {f : α → α} {u v : α} :
    ∀ (n : ℕ) (e : α) (r : List α), (∀ k, 0 < k → k ≤ n → f^[k] e ≠ u) →
    ((∃ x, [x, v] <:+: List.iterate f e (n + 1) ++ r ∧ f x = u) ↔
      f^[n + 1] e = u ∧ [v] <+: r ∨ ∃ x, [x, v] <:+: r ∧ f x = u)
  | 0, e, r, _ => by
    simp only [List.iterate, List.cons_append, List.nil_append, List.infix_cons_iff,
      List.cons_prefix_cons, or_and_right, exists_or, and_assoc, exists_eq_left]
    exact or_congr and_comm Iff.rfl
  | n + 1, e, r, h => by
    have ih := exists_infix_iterate_append (v := v) n (f e) r fun k hk hk' =>
      h (k + 1) (Nat.succ_pos k) (Nat.succ_le_succ hk')
    rw [List.iterate, List.cons_append]
    simp only [List.infix_cons_iff, List.cons_prefix_cons, or_and_right, exists_or, ih, and_assoc,
      exists_eq_left]
    refine or_iff_right fun h' => h 1 Nat.one_pos (Nat.succ_le_succ (Nat.zero_le n)) h'.2

end FurtherTheorems.WalkerWang

open FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- The neighbours in a sequence of visits between which it comes to the middle of an edge. -/
theorem exists_infix_flatMap_iff {u v z : Γ.SidePoint K.mid K.corner} (hu : u.2.1 = false) :
    ∀ l : List (Γ.SidePoint K.mid K.corner), (∀ e ∈ l, e.2.1 = false) →
      ((∃ x, [x, v] <:+: l.flatMap K.visitPoints ++ [z] ∧ K.next x = u) ↔
        ∃ e, [e, v] <:+: l ++ [z] ∧ K.nextEntry e = u)
  | [], _ => by simp [List.infix_cons_iff]
  | e :: l, h => by
    have he := h e List.mem_cons_self
    have ih := exists_infix_flatMap_iff (v := v) (z := z) hu l fun e he =>
      h e (List.mem_cons_of_mem _ he)
    obtain ⟨n, hn⟩ : ∃ n, K.visitLength e = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (K.visitLength_spec he).1).symm⟩
    rw [List.flatMap_cons, List.append_assoc, PlaquetteCurves.visitPoints, hn,
      exists_infix_iterate_append, ih]
    · have hv : [v] <+: l.flatMap K.visitPoints ++ [z] ↔ [v] <+: l ++ [z] := by
        rcases l with _ | ⟨a, l⟩
        · rfl
        · obtain ⟨m, hm⟩ : ∃ m, K.visitLength a = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
            (K.visitLength_spec (h a (by simp))).1).symm⟩
          rw [List.flatMap_cons, PlaquetteCurves.visitPoints, hm]
          simp [List.iterate]
      rw [hv, ← hn, List.cons_append]
      simp only [List.infix_cons_iff, List.cons_prefix_cons, or_and_right, exists_or, and_assoc,
        exists_eq_left]
      exact or_congr and_comm Iff.rfl
    · intro k hk hk' h'
      rw [← h', K.side_iterate_of_lt hk (by omega)] at hu
      exact Bool.noConfusion hu

/-- The path comes to the middle of an edge at `u` and goes on at `v` exactly between two visits. -/
theorem exists_infix_iff (C : StringPath K) {u v : Γ.SidePoint K.mid K.corner}
    (hu : u.2.1 = false) :
    (∃ x, [x, v] <:+: C.start :: (C.inner ++ [C.stop]) ∧ K.next x = u) ↔ ∃ i < C.visitCount,
      joinPoint (K.exitPoint (C.entryPoint i)) = u ∧ C.entryPoint (i + 1) = v := by
  rw [← List.cons_append, C.cons_inner_eq_flatMap, exists_infix_flatMap_iff hu C.entries
    fun e he => by simpa using (List.mem_filter.1 he).2]
  have hj : ∀ i, joinPoint (K.exitPoint (C.entryPoint i)) = K.nextEntry (C.entryPoint i) := fun i =>
    K.joinPoint_exitPoint (C.entryPoint_side i)
  have hget : ∀ i ≤ C.visitCount, (C.entries ++ [C.stop])[i]? = some (C.entryPoint i) := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [List.getElem?_append_left hi, C.entryPoint_of_lt hi]
      exact List.getElem?_eq_getElem hi
    · rw [C.entryPoint_visitCount]
      exact List.getElem?_concat_length
  have hl : (C.entries ++ [C.stop]).length = C.visitCount + 1 := List.length_append
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, hi, h'⟩ := List.infix_iff_getElem?.1 he
    rw [hl] at hi
    have hi : i < C.visitCount := by
      change 2 + i ≤ _ at hi
      omega
    have h₀ := h' 0 (by simp)
    have h₁ := h' 1 (by simp)
    rw [zero_add, hget i hi.le] at h₀
    rw [add_comm, hget (i + 1) hi] at h₁
    refine ⟨i, hi, (hj i).trans ?_, Option.some.inj h₁⟩
    rw [Option.some.inj h₀]
    exact h
  · rintro ⟨i, hi, h, rfl⟩
    refine ⟨C.entryPoint i, List.infix_iff_getElem?.2 ⟨i, ?_, ?_⟩, (hj i).symm.trans h⟩
    · rw [hl]
      change 2 + i ≤ _
      omega
    · rintro (_ | _ | m) hm
      · rw [zero_add]
        exact hget i hi.le
      · rw [show 0 + 1 + i = i + 1 by omega]
        exact hget (i + 1) hi
      · simp at hm

end FurtherNotions.BoundaryStrings.StringPath
