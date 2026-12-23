/-
The chord diagram of the chords between the edges of a link picture on the link.
-/
import Canon.Lemmas.Kontsevich.Link.EdgePoint
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram

/-!
# The chord diagram of a pairing on the edges of a link picture

A link picture presents a Morse link, and at decreasing heights a word names pairs of edges of
the picture on which these heights occur.  The points of the link on these edges give a pairing
of the Kontsevich integral; its chord diagram is the diagram of the word on the circles of the
components.

## Main results

* `LinkPicture.PresentsBy.edgeParam_le_edgeParam_iff`: the order along a component of two points
  on edges of that component is the order of the artificial feet of the word.
* `LinkPicture.PresentsBy.ofEndpoints_edgeChord`: the chord diagram of the pairing of a word is
  the diagram of the word.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPicture.PresentsBy

variable {L : Link3 k} {M : LinkPicture k} {P : Fin k → Picture}
  {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {s : ∀ i, Fin ((P i).c + 1) → ℝ}

/-- The order along a component of the points of two of its edges at two of a decreasing
sequence of heights is the order of the artificial feet of the two chords on these edges. -/
theorem edgeParam_le_edgeParam_iff (hP : M.PresentsBy L P φ s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) {j j' : Fin m} {x y : Σ i, Fin (P i).c} (hxy : x.1 = y.1)
    (hx : (P x.1).Alive x.2 (τ j)) (hy : (P y.1).Alive y.2 (τ j')) :
    edgeParam (L.component x.1) (s x.1) x.2 (τ j) ≤
        edgeParam (L.component y.1) (s y.1) y.2 (τ j') ↔
      footCoord M.up M.rank m j (φ x) ≤ footCoord M.up M.rank m j' (φ y) := by
  obtain ⟨i, a⟩ := x
  obtain ⟨i', a'⟩ := y
  obtain rfl : i = i' := hxy
  rw [hP.assembly.footCoord_apply, hP.assembly.footCoord_apply,
    (hP.presents i).edgeParam_le_edgeParam_iff hτ hx hy,
    Invariance.footCoord_le_footCoord_iff (P i).up j.2 j'.2]
  simp only [Fin.val_fin_le]

/-- The chord diagram of the pairing of a word at decreasing heights is the diagram of the
word. -/
theorem ofEndpoints_edgeChord (hP : M.PresentsBy L P φ s) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    ofEndpoints (fun j b => bif b then (edgeChord L P φ s (w j) (τ j)).2
      else (edgeChord L P φ s (w j) (τ j)).1) = wordDiagram M.up M.comp M.rank w := by
  have hT := Real.two_pi_pos
  -- the edges of the feet, their edges in the pictures of the components and their parameters
  have hal : ∀ j b, M.Alive (bif b then (w j).2 else (w j).1) (τ j) := by
    intro j b
    cases b
    · exact (ha j).1
    · exact (ha j).2
  set X : Fin m → Bool → Σ i, Fin (P i).c :=
    fun j b => φ.symm (bif b then (w j).2 else (w j).1) with hX
  have hφX : ∀ j b, φ (X j b) = bif b then (w j).2 else (w j).1 := fun j b =>
    φ.apply_symm_apply _
  have halX : ∀ j b, (P (X j b).1).Alive (X j b).2 (τ j) := fun j b =>
    (hP.alive_iff _ _).1 (hal j b)
  set x : Fin m → Bool → ℝ := fun j b =>
    edgeParam (L.component (X j b).1) (s (X j b).1) (X j b).2 (τ j) with hx
  have hmem : ∀ j b,
      x j b ∈ Ioo (s (X j b).1 (X j b).2.castSucc) (s (X j b).1 (X j b).2.succ) :=
    fun j b => (hP.presents _).edgeParam_mem (halX j b)
  have hwin : ∀ j b, toIcoMod hT (s (X j b).1 0) (x j b) = x j b := fun j b =>
    (toIcoMod_eq_self hT).2 ((hP.presents _).mem_Ico_of_mem_Ioo (hmem j b))
  -- the points of the circles
  set Q : Fin m → Bool → Fin k × ℝ := fun j b => ((X j b).1, toIcoMod hT 0 (x j b)) with hQd
  have hQe : ∀ j b, Q j b = edgePoint L P φ s (bif b then (w j).2 else (w j).1) (τ j) :=
    fun _ _ => rfl
  have hinj : ∀ j b j' b', Q j b = Q j' b' → j = j' ∧ b = b' := by
    intro j b j' b' h
    have h3 : j = j' := by
      apply hτ.injective
      rw [← hP.height_edgePoint (hal j b), ← hP.height_edgePoint (hal j' b'), ← hQe, ← hQe,
        h]
    subst h3
    refine ⟨rfl, ?_⟩
    rw [hQe, hQe] at h
    have h4 := hP.edgePoint_injective (hal j b) (hal j b') h
    cases b <;> cases b'
    · rfl
    · exact absurd h4 (hw j).ne
    · exact absurd h4 (hw j).ne'
    · rfl
  -- the chords list their feet in the order of the circles
  have hsw : (fun j b => bif b then (edgeChord L P φ s (w j) (τ j)).2
      else (edgeChord L P φ s (w j) (τ j)).1) =
      fun j b => Q ((1 : Equiv.Perm (Fin m)) j)
        (xor (decide (¬ toLex (Q j false) < toLex (Q j true))) b) := by
    funext j b
    by_cases hlt : toLex (Q j false) < toLex (Q j true)
    · have hc : edgeChord L P φ s (w j) (τ j) = (Q j false, Q j true) := if_pos hlt
      rw [hc]
      cases b <;> simp [hlt]
    · have hc : edgeChord L P φ s (w j) (τ j) = (Q j true, Q j false) := if_neg hlt
      rw [hc]
      cases b <;> simp [hlt]
  rw [hsw, ofEndpoints_relabel Q hinj 1]
  -- on each circle, the window of parameters that starts at the first critical parameter
  have hQ : ofEndpoints Q = ofEndpoints fun j b => ((X j b).1, x j b) := by
    have h := ofEndpoints_toIcoMod hT (fun j b => ((X j b).1, x j b)) fun i => s i 0
    simp only [hwin] at h
    exact h.symm
  rw [hQ]
  unfold wordDiagram
  refine ofEndpoints_congr (fun j b => ?_) fun j b j' b' hc => ?_
  · show (X j b).1 = M.comp (bif b then (w j).2 else (w j).1)
    rw [← hφX j b, hP.assembly.comp]
  · show x j b ≤ x j' b' ↔ footCoord M.up M.rank m j (bif b then (w j).2 else (w j).1) ≤
      footCoord M.up M.rank m j' (bif b' then (w j').2 else (w j').1)
    rw [← hφX j b, ← hφX j' b']
    exact hP.edgeParam_le_edgeParam_iff hτ hc (halX j b) (halX j' b')

end LinkPicture.PresentsBy

end LinkInvariance

end Kontsevich

end
