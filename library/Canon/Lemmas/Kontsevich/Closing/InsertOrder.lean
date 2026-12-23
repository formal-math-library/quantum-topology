/-
The cyclic orders of the edges of a closed string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Canon.Lemmas.Kontsevich.Link.ZigzagPicture
import Canon.Lemmas.StrandChord.ClosedPlat.InsertTangle

/-!
# The cyclic orders of a closed string picture

A string picture is closed by one returning edge for each string
(`StrandChord.ClosedPlat.insertOrder`): a component runs through the edges of its string from
the top to the bottom and comes back by its returning edge.

* `Kontsevich.Closing.head?_strandList`, `Kontsevich.Closing.getLast?_strandList`: the first
  and the last edge in the list of a string.
* `Kontsevich.Closing.formPerm_insertOrder_next`,
  `Kontsevich.Closing.formPerm_insertOrder_last`,
  `Kontsevich.Closing.formPerm_insertOrder_return`: the edge after an edge.
-/

open StrandChord.ClosedPlat

namespace Kontsevich

namespace Closing

open Milnor

variable {c m : ℕ}

/-- The edges of a closed tangle in the list of a component. -/
theorem mem_insertOrder {strand : Fin c → Fin m} {e : Fin (c + m)} {i : Fin m} :
    e ∈ insertOrder strand i ↔ insertComp strand e = i := by
  induction e using Fin.addCases with
  | left x =>
    have h : Fin.castAdd m x ≠ Fin.natAdd c i := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [insertOrder, insertComp, mem_strandList, h]
  | right j =>
    have h : ∀ x, Fin.castAdd m x ≠ Fin.natAdd c j := fun x h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [insertOrder, insertComp, h, eq_comm]

/-- No edge is repeated in the list of a component of a closed tangle. -/
theorem nodup_insertOrder (strand : Fin c → Fin m) (i : Fin m) :
    (insertOrder strand i).Nodup := by
  refine List.Nodup.append
    (((List.nodup_finRange c).filter _).map (Fin.castAdd_injective _ _))
    (List.nodup_singleton _) ?_
  intro e he he'
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  simp [Fin.ext_iff] at he'
  omega

variable {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-- The first edge of a string stands first in its list. -/
theorem head?_strandList (hM : M.IsMorseLike h p) {x : Fin M.c} (hx : M.IsFirst x) :
    (strandList M.strand (M.strand x)).head? = some x := by
  obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem (mem_strandList.mpr (rfl : M.strand x = M.strand x)))
  rw [hl, List.head?_cons]
  refine congrArg some ?_
  have hy : M.strand y = M.strand x := mem_strandList.mp (hl ▸ List.mem_cons_self)
  by_contra hne
  have hlt : y < x := by
    have hxl : x ∈ l := (List.mem_cons.mp
      (hl ▸ mem_strandList.mpr (rfl : M.strand x = M.strand x))).resolve_left (Ne.symm hne)
    exact (List.pairwise_cons.mp (hl ▸ pairwise_strandList M.strand (M.strand x))).1 x hxl
  have h0 : (y : ℕ) < x := hlt
  refine hx ⟨(x : ℕ) - 1, by omega⟩ (by simp only; omega) (le_antisymm ?_ ?_)
  · exact hM.strand_mono (Fin.le_def.2 (by simp only; omega))
  · exact hy.ge.trans (hM.strand_mono (Fin.le_def.2 (by simp only; omega)))

/-- The last edge of a string stands last in its list. -/
theorem getLast?_strandList (hM : M.IsMorseLike h p) {x : Fin M.c} (hx : ¬ M.IsTip x) :
    (strandList M.strand (M.strand x)).getLast? = some x := by
  obtain ⟨l, y, hl⟩ := (List.eq_nil_or_concat' (strandList M.strand (M.strand x))).resolve_left
    (List.ne_nil_of_mem (mem_strandList.mpr (rfl : M.strand x = M.strand x)))
  rw [hl, List.getLast?_concat]
  refine congrArg some ?_
  have hy : M.strand y = M.strand x := mem_strandList.mp (hl ▸ by simp)
  by_contra hne
  have hlt : x < y := by
    have hxl : x ∈ l := ((List.mem_append.mp
      (hl ▸ mem_strandList.mpr (rfl : M.strand x = M.strand x))).resolve_right
        fun h' => hne (List.mem_singleton.mp h').symm)
    exact (List.pairwise_append.mp (hl ▸ pairwise_strandList M.strand (M.strand x))).2.2 x hxl y
      (List.mem_singleton_self y)
  have h0 : (x : ℕ) < y := hlt
  have hc : (x : ℕ) + 1 < M.c := by omega
  refine hx ⟨hc, le_antisymm ?_ ?_⟩
  · exact (hM.strand_mono (Fin.le_def.2 (by simp only; omega))).trans hy.le
  · exact hM.strand_mono (Fin.le_def.2 (by simp only; omega))

/-- The edge after an edge that ends at a critical point of its string. -/
theorem formPerm_insertOrder_next {x : Fin M.c} (hx : M.IsTip x) :
    (insertOrder M.strand (M.strand x)).formPerm (Fin.castAdd m x) =
      Fin.castAdd m (M.next x) := by
  obtain ⟨A, B, hAB⟩ := exists_append_cons_cons_of_pairwise
    (pairwise_strandList M.strand (M.strand x)) (fun _ _ hab hba => lt_asymm hab hba)
    (mem_strandList.mpr rfl) (mem_strandList.mpr hx.strand_next)
    (show x < M.next x by
      rw [Fin.lt_def, hx.val_next]
      omega)
    (fun z _ h1 h2 => by
      rw [Fin.lt_def] at h1 h2
      rw [hx.val_next] at h2
      omega)
  refine LinkInvariance.formPerm_apply_of_eq_append (P := A.map (Fin.castAdd m))
    (S := B.map (Fin.castAdd m) ++ [Fin.natAdd M.c (M.strand x)]) (nodup_insertOrder _ _) ?_
  rw [insertOrder, hAB]
  simp

/-- The edge after the last edge of a string is its returning edge. -/
theorem formPerm_insertOrder_last (hM : M.IsMorseLike h p) {x : Fin M.c} (hx : ¬ M.IsTip x) :
    (insertOrder M.strand (M.strand x)).formPerm (Fin.castAdd m x) =
      Fin.natAdd M.c (M.strand x) := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp (getLast?_strandList hM hx)
  refine LinkInvariance.formPerm_apply_of_eq_append (P := l.map (Fin.castAdd m)) (S := [])
    (nodup_insertOrder _ _) ?_
  rw [insertOrder, hl]
  simp

/-- The edge after a returning edge is the first edge of its string. -/
theorem formPerm_insertOrder_return (hM : M.IsMorseLike h p) {x : Fin M.c} (hx : M.IsFirst x) :
    (insertOrder M.strand (M.strand x)).formPerm (Fin.natAdd M.c (M.strand x)) =
      Fin.castAdd m x := by
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (head?_strandList hM hx)
  refine LinkInvariance.formPerm_apply_of_eq_cons_of_eq_append
    (G := l.map (Fin.castAdd m) ++ [Fin.natAdd M.c (M.strand x)])
    (F := (x :: l).map (Fin.castAdd m)) ?_ ?_ <;> simp [insertOrder, hl]

end Closing

end Kontsevich
