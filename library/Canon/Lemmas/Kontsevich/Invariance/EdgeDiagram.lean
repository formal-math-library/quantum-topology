/-
The chord diagram of the chords between the edges of a picture on the knot.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords
import Canon.Lemmas.Kontsevich.Invariance.WordOrder
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# The chord diagram of a pairing on the edges of a picture

A picture presents a Morse knot, and at decreasing heights a word names pairs of edges of the
picture on which these heights occur.  The points of the knot on these edges give a pairing of
the Kontsevich integral; its chord diagram is the diagram of the word.

## Main results

* `Picture.PresentsBy.edgeParam_le_edgeParam_iff`: the order along the knot of two points on
  edges.
* `Picture.PresentsBy.ofEndpoints_edgeChord`: the chord diagram of the pairing of a word is the
  diagram of the word.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The arc of an edge lies before the arc of a later edge. -/
theorem lt_of_mem_Ioo_of_lt (hP : M.PresentsBy K s) {e e' : Fin M.c} (h : e < e') {x x' : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) (hx' : x' ∈ Ioo (s e'.castSucc) (s e'.succ)) :
    x < x' := by
  have h1 : e.succ ≤ e'.castSucc := by
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    exact Nat.succ_le_of_lt h
  exact hx.2.trans_le ((hP.strictMono.monotone h1).trans hx'.1.le)

/-- The order along the knot of the points of two edges at two of a decreasing sequence of
heights: the point of the earlier edge comes first, and on one edge the points come in the order
of their heights if the edge is ascending, and against it if the edge is descending. -/
theorem edgeParam_le_edgeParam_iff (hP : M.PresentsBy K s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) {j j' : Fin m} {e e' : Fin M.c} (he : M.Alive e (τ j))
    (he' : M.Alive e' (τ j')) :
    edgeParam K s e (τ j) ≤ edgeParam K s e' (τ j') ↔
      e < e' ∨ (e = e' ∧ if M.up e then j' ≤ j else j ≤ j') := by
  have hx := hP.edgeParam_mem he
  have hx' := hP.edgeParam_mem he'
  rcases lt_trichotomy e e' with h | h | h
  · simp only [h, true_or, iff_true]
    exact (hP.lt_of_mem_Ioo_of_lt h hx hx').le
  · subst h
    simp only [lt_irrefl, false_or, true_and]
    have h1 := hP.height_edgeParam he
    have h2 := hP.height_edgeParam he'
    by_cases hu : M.up e = true
    · rw [if_pos hu, ← (hP.strictMonoOn_height hu).le_iff_le (Ioo_subset_Icc_self hx)
        (Ioo_subset_Icc_self hx'), h1, h2, hτ.le_iff_ge]
    · rw [if_neg hu, ← (hP.strictAntiOn_height (by simpa using hu)).le_iff_ge
        (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hx), h1, h2, hτ.le_iff_ge]
  · have h3 : ¬ e < e' := not_lt.2 h.le
    simp only [h3, h.ne', false_and, or_self, iff_false, not_le]
    exact hP.lt_of_mem_Ioo_of_lt h hx' hx

/-- The chord diagram of the pairing of a word at decreasing heights is the diagram of the
word. -/
theorem ofEndpoints_edgeChord (hP : M.PresentsBy K s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    ofEndpoints (fun j b => bif b then (edgeChord K s (w j) (τ j)).2
      else (edgeChord K s (w j) (τ j)).1) = wordDiagram M.up w := by
  have hT := Real.two_pi_pos
  -- the edges of the feet and their parameters
  have hal : ∀ j b, M.Alive (bif b then (w j).2 else (w j).1) (τ j) := by
    intro j b
    cases b
    · exact (ha j).1
    · exact (ha j).2
  set x : Fin m → Bool → ℝ := fun j b => edgeParam K s (bif b then (w j).2 else (w j).1) (τ j)
    with hx
  have hmem : ∀ j b, x j b ∈ Ioo (s (bif b then (w j).2 else (w j).1).castSucc)
      (s (bif b then (w j).2 else (w j).1).succ) := fun j b => hP.edgeParam_mem (hal j b)
  have hwin : ∀ j b, toIcoMod hT (s 0) (x j b) = x j b := fun j b =>
    (toIcoMod_eq_self hT).2 (hP.mem_Ico_of_mem_Ioo (hmem j b))
  -- the points of the circle
  set P : Fin m → Bool → Fin 1 × ℝ := fun j b => ((0 : Fin 1), toIcoMod hT 0 (x j b)) with hPd
  have hinj : ∀ j b j' b', P j b = P j' b' → j = j' ∧ b = b' := by
    intro j b j' b' h
    have h1 : toIcoMod hT 0 (x j b) = toIcoMod hT 0 (x j' b') := (Prod.mk.inj h).2
    have h2 : x j b = x j' b' :=
      eq_of_toIcoMod_eq (hP.mem_Ico_of_mem_Ioo (hmem j b)) (hP.mem_Ico_of_mem_Ioo (hmem j' b')) h1
    have h3 : j = j' := by
      apply hτ.injective
      rw [← hP.height_edgeParam (hal j b), ← hP.height_edgeParam (hal j' b')]
      exact congrArg _ h2
    subst h3
    refine ⟨rfl, ?_⟩
    have h4 := hP.eq_of_mem_Ioo (hmem j b) (h2 ▸ hmem j b')
    cases b <;> cases b'
    · rfl
    · exact absurd h4 (hw j).ne
    · exact absurd h4 (hw j).ne'
    · rfl
  -- the chords list their feet in the order of the circle
  have hsw : (fun j b => bif b then (edgeChord K s (w j) (τ j)).2
      else (edgeChord K s (w j) (τ j)).1) =
      fun j b => P ((1 : Equiv.Perm (Fin m)) j)
        (xor (decide (¬ (P j false).2 < (P j true).2)) b) := by
    funext j b
    by_cases hlt : (P j false).2 < (P j true).2
    · have hc : edgeChord K s (w j) (τ j) = (P j false, P j true) := if_pos hlt
      rw [hc]
      cases b <;> simp [hlt]
    · have hc : edgeChord K s (w j) (τ j) = (P j true, P j false) := if_neg hlt
      rw [hc]
      cases b <;> simp [hlt]
  rw [hsw, ofEndpoints_relabel P hinj 1]
  -- the window of parameters that starts at the first critical parameter
  have hQ : ofEndpoints P = ofEndpoints fun j b => ((0 : Fin 1), x j b) := by
    have h := ofEndpoints_toIcoMod hT (fun j b => ((0 : Fin 1), x j b)) fun _ => s 0
    simp only [hwin] at h
    exact h.symm
  rw [hQ]
  exact ofEndpoints_eq_wordDiagram M.up w x fun j b j' b' =>
    hP.edgeParam_le_edgeParam_iff hτ (hal j b) (hal j' b')

end Picture.PresentsBy

end Invariance

end Kontsevich

end
