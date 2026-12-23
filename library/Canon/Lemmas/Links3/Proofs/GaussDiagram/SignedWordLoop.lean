import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Lemmas.Links3.Proofs.GaussDiagram.KinkPlanar
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound

/-!
# Loops in a signed Gauss word

The tabulation of the small knots puts a loop into a signed Gauss word with
`VolumeConjecture.Expansion.SignedWord.withLoop`. On the official codes of planar words this adds a
curl of the same sign.

## Main results

* `Published3.Links.SignedWord.addsCurl_withLoop`
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord} {k : ℕ} {u s : Bool}

/-- A word with a new loop has one crossing more. -/
theorem size_withLoop : (W.withLoop k u s).size = W.size + 1 := by
  simp [size, withLoop]

/-- The new visits come at the place of the loop. -/
theorem word_withLoop : (W.withLoop k u s).word = W.word.take k ++
    visitCode (Fin.last W.size, u) :: visitCode (Fin.last W.size, !u) :: W.word.drop k := by
  cases u <;> simp [withLoop, insertAt, visitCode]

/-- A valid word stays valid when a loop is put in. -/
theorem valid_withLoop (h : W.Valid) : (W.withLoop k u s).Valid := by
  rw [Valid, size_withLoop, word_withLoop, mul_add, mul_one, List.range_succ, List.range_succ]
  have hp : (W.word.take k ++ W.word.drop k).Perm (List.range (2 * W.size)) := by
    rwa [List.take_append_drop]
  have hu : [visitCode (Fin.last W.size, u), visitCode (Fin.last W.size, !u)].Perm
      [2 * W.size, 2 * W.size + 1] := by
    cases u
    · simp [visitCode]
    · simpa [visitCode] using List.Perm.swap ..
  refine (List.perm_middle.trans (List.perm_middle.cons _)).trans ?_
  exact (List.perm_append_comm.trans (hp.append hu)).trans (by simp)

/-- Erasing the new loop gives back the word. -/
theorem erase_withLoop (h : W.Valid) : (W.withLoop k u s).erase [W.size] = W := by
  have hs : (W.withLoop k u s).survivors [W.size] = List.range W.size := by
    rw [survivors, size_withLoop, List.range_succ, List.filter_append, List.filter_eq_self.2]
    · simp
    · simpa using fun a ha => ha.ne
  have hi (i : ℕ) (hi : i < W.size) : (List.range W.size).idxOf i = i := by
    have := List.nodup_range.idxOf_getElem i (by simpa using hi)
    rwa [List.getElem_range] at this
  have hw (x) (hx : x ∈ W.word) : x / 2 < W.size := by
    have := h.mem_word_iff.1 hx
    omega
  have hf : (W.withLoop k u s).word.filter (fun x => (List.range W.size).contains (x / 2)) =
      W.word := by
    rw [word_withLoop, List.filter_append, List.filter_cons_of_neg, List.filter_cons_of_neg,
      ← List.filter_append, List.take_append_drop, List.filter_eq_self]
    · simpa using hw
    all_goals simp [visitCode_div_two]
  rw [erase, hs, renumber, hf]
  refine congrArg₂ SignedWord.mk ?_ ?_
  · refine (List.map_congr_left fun x hx => ?_).trans W.word.map_id
    rw [hi _ (hw x hx)]
    exact Nat.div_add_mod x 2
  · refine List.ext_getElem (by simp) fun i _ h => ?_
    simp [withLoop, List.getElem?_append_left h, List.getElem?_eq_getElem h]

/-- The new arrow of a word with a loop has the sign of the loop, the knot runs straight from one
end to the other, and without the arrow the old word is left. -/
theorem exists_arrow_withLoop (h : W.Valid) :
    ∃ c : Fin (W.withLoop k u s).gauss.numArrows, (W.withLoop k u s).gauss.isPositive c = s ∧
      (W.withLoop k u s).gauss.next (c, u) = (c, !u) ∧
        (W.withLoop k u s).gauss.IsErasure W.gauss {c} := by
  have hV := valid_withLoop (k := k) (u := u) (s := s) h
  have hW := erase_withLoop (k := k) (u := u) (s := s) h
  let c : Fin (W.withLoop k u s).size := ⟨W.size, by simp [size_withLoop]⟩
  refine ⟨c, List.getElem_concat_length rfl _, ?_, ?_⟩
  · rw [← hV.next_eq_iff, hV.nextVisit_eq (hV.visitCode_mem _)]
    have hr := word_withLoop (W := W) (k := k) (u := u) (s := s) ▸
      List.isRotated_append (l := W.word.take k)
    rw [List.formPerm_eq_of_isRotated hV.nodup hr]
    exact List.formPerm_apply_head _ _ _ (hr.nodup_iff.1 hV.nodup)
  · have he := exists_erasure_erase hV (cs := [W.size]) (hW.symm ▸ h) (S := {c}) fun a =>
      Finset.mem_singleton.trans (Fin.ext_iff.trans List.mem_singleton.symm)
    rwa [hW] at he

/-- A crossing that the knot passes twice in a row is a kink, whose place shows its sign. -/
theorem exists_isKink {D : Canon.LinkDiagram} {c : Fin D.numCrossings}
    (h : D.gaussDiagram.next (c, u) = (c, !u)) :
    ∃ r : Fin 4, D.IsKink c r ∧ decide (Even (r : ℕ)) = D.isPositive c := by
  obtain ⟨h₁, h₂⟩ := Canon.LinkDiagram.edge_of_next h
  simp only [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot] at h₁ h₂
  cases u <;> cases hs : D.isPositive c <;> rw [hs] at h₁ h₂
  · exact ⟨1, h₂, by decide⟩
  · exact ⟨2, h₁, by decide⟩
  · exact ⟨3, h₁, by decide⟩
  · exact ⟨0, h₂, by decide⟩

/-- The official code of a planar word. -/
def code (h : W.IsPlanarWord) : Diagram.PD :=
  Diagram.PD.ofUnoriented W.diagram.toUnorientedDiagram h.isPlanar_diagram

/-- **Loops.**  A loop put into a planar word gives a planar word, and the code of the new word is
the code of the old one with a curl of the same sign added. -/
theorem addsCurl_withLoop (h : W.IsPlanarWord) (k : ℕ) (u s : Bool) :
    ∃ h' : (W.withLoop k u s).IsPlanarWord, (code h).AddsCurl s (code h') := by
  have hc := exists_arrow_withLoop (k := k) (u := u) (s := s) h.1
  rw [← gaussDiagram_diagram W, ← gaussDiagram_diagram (W.withLoop k u s)] at hc
  obtain ⟨c, hs, hn, he⟩ := hc
  obtain ⟨e, he, -⟩ := Canon.LinkDiagram.isErasure_of_gaussDiagram he
  obtain ⟨r, hk, hr⟩ := exists_isKink hn
  have hP := KinkPlanar.isPlanar_of_isKink hk he h.isPlanar_diagram
  have hA := UnorientedMoves.addsCurl_ofUnoriented h.isPlanar_diagram hP hk he
  rw [hr.trans hs] at hA
  exact ⟨⟨valid_withLoop h.1, .inr ((isPlanar_diagram_iff (valid_withLoop h.1) c.pos).1 hP)⟩, hA⟩

end Published3.Links.SignedWord
