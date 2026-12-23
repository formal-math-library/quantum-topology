/-
Every component of the designed grid runs through a left end of a slot.
-/
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.WordAppend

/-!
# The components of the designed grid through the cut

In the designed grid of a word with all blocks showing crossings the strand at a position follows
the permutation of the strands.  So if every strand passes one of the first `n` positions, every
component passes a left end of one of these.

## Main results

* `FloerLinks.GrigsbyNi.Braided.HasMeetings.exists_comp_left`
-/

open Grid Grid.BraidGrid Braid Braid.ClosedBraid

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

variable {m n : ℕ} {w : List (Fin (m - 1) × Bool)}

variable (w) in
/-- The column that leaves the strand at a position before a letter, or after the last one. -/
def leavingCol (t : ℕ) (ht : t ≤ w.length) (k : Fin m) : Fin (size w) :=
  colIdx w (colX w (crossings w) (.strand k ⟨t, Nat.lt_succ_of_le ht⟩))

/-- The column after a numbered column. -/
theorem next_colIdx (c : Col w) :
    (diagram w (crossings w)).next (colIdx w c) =
      colIdx w (colX w (crossings w) (rowO w c)) := by
  rw [Diagram.next_apply, Equiv.symm_apply_eq, diagram_O, diagram_X, rowX_colX]

/-- A step of the strand at a position goes on to the position after the letter. -/
theorem sameCycle_leavingCol_succ (t : Fin w.length) (k : Fin m) :
    (diagram w (crossings w)).next.SameCycle (leavingCol w t t.isLt.le k)
      (leavingCol w (t + 1) t.isLt (BraidGroup.adjSwap m (w.get t).1 k)) := by
  set N := (diagram w (crossings w)).next
  have hstep : leavingCol w t t.isLt.le k = colIdx w (.step t k) := by
    have h : (⟨t, Nat.lt_succ_of_le t.isLt.le⟩ : Fin (w.length + 1)) = t.castSucc := rfl
    rw [leavingCol, h]
    simp [colX, (Fin.castSucc_lt_last t).ne]
  have hswap : BraidGroup.adjSwap m (w.get t).1 = Equiv.swap (lo w t) (hi w t) := rfl
  have hblock : ∀ u, N.SameCycle (colIdx w (.step t (side w t u)))
      (colIdx w (colX w (crossings w) (.strand (side w t (!u)) t.succ))) := fun u => by
    have h1 : N (colIdx w (.step t (side w t u))) = colIdx w (.exit t (sgn w t ^^ u)) := by
      simp only [N, next_colIdx]
      cases u <;> simp [rowO, side, colX, (lo_ne_hi w t).symm]
    have h2 : N (colIdx w (.exit t (sgn w t ^^ u))) =
        colIdx w (colX w (crossings w) (.strand (side w t (!u)) t.succ)) := by
      simp only [N, next_colIdx]
      cases u <;> cases hs : sgn w t <;> simp [rowO, hs]
    exact ⟨2, by rw [show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, pow_one,
      Equiv.Perm.mul_apply, h1, h2]⟩
  rw [hstep, hswap, leavingCol]
  by_cases hlo : k = lo w t
  · subst hlo
    rw [Equiv.swap_apply_left]
    exact hblock false
  by_cases hhi : k = hi w t
  · subst hhi
    rw [Equiv.swap_apply_right]
    exact hblock true
  rw [Equiv.swap_apply_of_ne_of_ne hlo hhi]
  refine ⟨1, ?_⟩
  simp only [N, zpow_one, next_colIdx, rowO, hlo, hhi, if_false]
  rfl

/-- The left end of a position is on the component of its strand at every time. -/
theorem sameCycle_left_leavingCol (k : Fin m) : ∀ t, ∀ ht : t ≤ w.length,
    (diagram w (crossings w)).next.SameCycle (colIdx w (.left k))
      (leavingCol w t ht (strandPerm (w.take t) k)) := by
  intro t
  induction t with
  | zero =>
    intro ht
    refine ⟨1, ?_⟩
    simp only [zpow_one, next_colIdx, rowO, List.take_zero, strandPerm_nil,
      Equiv.Perm.one_apply, leavingCol]
    rfl
  | succ t ih =>
    intro ht
    refine (ih (by omega)).trans ?_
    rw [strandPerm_take_succ w ⟨t, ht⟩ k]
    exact sameCycle_leavingCol_succ ⟨t, ht⟩ _

/-- The left ends follow the permutation of the strands. -/
theorem sameCycle_left_strandPerm (k : Fin m) :
    (diagram w (crossings w)).next.SameCycle (colIdx w (.left k))
      (colIdx w (.left (strandPerm w k))) := by
  have h := sameCycle_left_leavingCol (w := w) k w.length le_rfl
  rw [List.take_length] at h
  refine h.trans ⟨1, ?_⟩
  have he : (⟨w.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (w.length + 1)) = Fin.last _ := rfl
  simp only [zpow_one, leavingCol, he, colX, dite_true, next_colIdx, rowO]

/-- Every column is on the component of a left end. -/
theorem exists_sameCycle_left (c : Fin (size w)) :
    ∃ k, (diagram w (crossings w)).next.SameCycle (colIdx w (.left k)) c := by
  set N := (diagram w (crossings w)).next
  have hleave : ∀ t, ∀ ht : t ≤ w.length, ∀ k, ∃ k₀,
      N.SameCycle (colIdx w (.left k₀)) (leavingCol w t ht k) := fun t ht k =>
    ⟨(strandPerm (w.take t)).symm k, by
      have h := sameCycle_left_leavingCol (w := w) ((strandPerm (w.take t)).symm k) t ht
      rwa [Equiv.apply_symm_apply] at h⟩
  have hleave' : ∀ t : Fin w.length, ∀ k, ∃ k₀,
      N.SameCycle (colIdx w (.left k₀)) (colIdx w (.step t k)) := fun t k => by
    obtain ⟨k₀, h⟩ := hleave t t.isLt.le k
    have he : (⟨t, Nat.lt_succ_of_le t.isLt.le⟩ : Fin (w.length + 1)) = t.castSucc := rfl
    rw [leavingCol, he] at h
    simp only [colX, (Fin.castSucc_lt_last t).ne, dite_false, Fin.castPred_castSucc] at h
    exact ⟨k₀, h⟩
  obtain ⟨d, rfl⟩ := (colIdx w).surjective c
  rcases d with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · exact ⟨k, .refl _ _⟩
  · exact hleave' t k
  · obtain ⟨k₀, h⟩ := hleave' t (side w t (sgn w t ^^ e))
    refine ⟨k₀, h.trans ⟨1, ?_⟩⟩
    simp only [N, zpow_one, next_colIdx]
    cases e <;> cases hs : sgn w t <;> simp [rowO, side, colX, hs, (lo_ne_hi w t).symm]
  · obtain ⟨k₀, h⟩ := hleave w.length le_rfl k
    have he : (⟨w.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (w.length + 1)) = Fin.last _ := rfl
    simp only [leavingCol, he, colX, dite_true] at h
    exact ⟨k₀, h⟩

/-- **The components through the cut.**  If every strand passes one of the first `n` positions,
every component of the designed grid passes a left end of one of these. -/
theorem HasMeetings.exists_comp_left (hw : HasMeetings w n) (c : Fin (size w)) :
    ∃ k : Fin m, (k : ℕ) < n ∧ (diagram w (crossings w)).comp c =
      (diagram w (crossings w)).comp (colIdx w (.left k)) := by
  obtain ⟨k₀, h₀⟩ := exists_sameCycle_left c
  obtain ⟨k, hk, hkk⟩ := hw k₀
  obtain ⟨j, -, rfl⟩ := hkk.exists_pow_eq'
  refine ⟨_, hk, (Diagram.comp_eq_comp_iff _).2 (h₀.symm.trans ?_)⟩
  clear hk hkk
  induction j with
  | zero => exact .refl _ _
  | succ j ih =>
    refine ih.trans ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact sameCycle_left_strandPerm _

end FloerLinks.GrigsbyNi.Braided
