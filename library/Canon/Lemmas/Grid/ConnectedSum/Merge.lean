/-
The corner line of a normal form merged.
-/
import Canon.Lemmas.Grid.ConnectedSum.CornerSum
import Canon.Lemmas.Grid.LabelledMoves
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# Merging the last line of a normal form

A diagram of a knot of size at least three with `O`s in the lower left and top right squares and
an `X` in the lower right square is a stabilization, up to cyclic permutations, of a diagram with
one line less and an `O` in the lower left square, and its block sums are the corner sums of the
latter.

## Main results

* `Grid.Diagram.exists_merge`: the smaller diagram.
* `Grid.Diagram.isCornerSum_swapMarks_blockSum`: the block sum is a corner sum.
-/

open Fin GridConcordance

namespace Grid

namespace Diagram

/-- A rotation of the lines is a labelled cyclic permutation. -/
theorem lMoveEquiv_lineConj {n : ℕ} [NeZero n] {G G' : Diagram n} (hO : G'.O = lineConj G.O)
    (hX : G'.X = lineConj G.X) :
    G.LMoveEquiv (fun _ => (0 : Fin 1)) G' (fun _ => 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine LMoveEquiv.of_cyclicPermutation ⟨-1, 1, ?_, ?_, fun _ => rfl⟩
  all_goals
    first | rw [hO] | rw [hX]
    refine Equiv.ext fun i => ?_
    simp only [lineConj, Equiv.Perm.mul_apply, Equiv.symm_apply_eq, finCycle_apply, finRotate_apply]
    abel_nf

/-- A diagram of a knot of size at least three has no square of four marks. -/
theorem X_zero_ne_last {k : ℕ} {G : Diagram (k + 1)} (hk : 2 ≤ k)
    (hknot : ∀ i j, G.comp i = G.comp j) (hO : G.O 0 = 0) (hOl : G.O (last k) = last k)
    (hXl : G.X (last k) = 0) : G.X 0 ≠ last k := by
  intro h
  have hnext : ∀ i, (i = 0 ∨ i = last k) → (G.next i = 0 ∨ G.next i = last k) := by
    rintro i (rfl | rfl)
    · right
      simp only [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      rw [hO, hXl]
    · left
      simp only [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      rw [hOl, h]
  have key : ∀ t : ℕ, (G.next ^ t) 0 = 0 ∨ (G.next ^ t) 0 = last k := fun t => by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hnext _ ih
  obtain ⟨t, -, -, ht⟩ := (G.comp_eq_comp_iff.1 (hknot 0 ⟨1, by omega⟩)).exists_pow_eq''
  rcases key t with e | e
  · have := congrArg Fin.val (ht.symm.trans e)
    simp at this
  · have := congrArg Fin.val (ht.symm.trans e)
    simp at this
    omega

variable {k : ℕ} [NeZero k]

omit [NeZero k] in
/-- The values of a permutation without its fixed first line. -/
theorem val_tailPerm {y : Equiv.Perm (Fin (k + 1))} (hy : y 0 = 0) (i : Fin k) :
    (tailPerm y i : ℕ) + 1 = y i.succ := by
  rw [← Fin.val_succ, succ_tailPerm y hy]

/-- **The merged diagram.** -/
theorem exists_merge {G : Diagram (k + 1)} (hb : (swapMarks G).IsBlockRight) (hk : 2 ≤ k)
    (hknot : ∀ i j, G.comp i = G.comp j) :
    ∃ g : Diagram k, g.O 0 = 0 ∧ lineConj g.O = tailPerm G.O ∧
      lineConj g.X = tailPerm (G.X * Equiv.swap 0 (last k)) ∧
      g.LMoveEquiv (fun _ => (0 : Fin 1)) G (fun _ => 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hO : G.O 0 = 0 := hb.1
  have hOl : G.O (last (m + 2)) = last (m + 2) := hb.2.1
  have hXl : G.X (last (m + 2)) = 0 := hb.2.2
  have hX0 := X_zero_ne_last hk hknot hO hOl hXl
  set Y := G.X * Equiv.swap 0 (last (m + 2)) with hY
  have hY0 : Y 0 = 0 := by rw [hY, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hXl]
  set tO := tailPerm G.O
  set tX := tailPerm Y
  have hYv : ∀ i : Fin (m + 2), Y i.succ = if i = last (m + 1) then G.X 0 else G.X i.succ := by
    intro i
    rw [hY, Equiv.Perm.mul_apply]
    split_ifs with hi
    · rw [hi, Fin.succ_last, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)]
      exact fun e => hi (Fin.succ_injective _ (e.trans (Fin.succ_last _).symm))
  have hne : ∀ i, tO i ≠ tX i := by
    intro i h
    have h' : G.O i.succ = Y i.succ := by
      rw [← succ_tailPerm _ hO, ← succ_tailPerm _ hY0]
      exact congrArg Fin.succ h
    rw [hYv] at h'
    split_ifs at h' with hi
    · rw [hi, Fin.succ_last, hOl] at h'
      exact hX0 h'.symm
    · exact G.O_ne_X _ h'
  -- the merged diagram and the shift of the larger
  let c := finRotate (m + 2)
  let g' : Diagram (m + 2) := ⟨tO, tX, hne⟩
  let g : Diagram (m + 2) := ⟨c * tO * c.symm, c * tX * c.symm,
    fun i h => hne (c.symm i) (c.injective h)⟩
  let S : Diagram (m + 2).succ := ⟨lineConj G.O, lineConj G.X, fun i h => G.O_ne_X _
    ((finRotate _).symm.injective h)⟩
  have hconj : ∀ t : Equiv.Perm (Fin (m + 2)), lineConj (c * t * c.symm) = t := fun t =>
    Equiv.ext fun i => by simp [lineConj, c]
  refine ⟨g, ?_, hconj tO, hconj tX, ?_⟩
  · change c (tO (c.symm 0)) = 0
    have h1 : c.symm 0 = last (m + 1) := by
      rw [Equiv.symm_apply_eq]
      simp [c]
    have h2 : tO (last (m + 1)) = last (m + 1) :=
      Fin.succ_injective _ (by rw [succ_tailPerm _ hO, Fin.succ_last, hOl])
    rw [h1, h2]
    simp [c]
  have e1 : g.LMoveEquiv (fun _ => (0 : Fin 1)) g' (fun _ => 0) :=
    lMoveEquiv_lineConj (hconj tO).symm (hconj tX).symm
  have e3 : S.LMoveEquiv (fun _ => (0 : Fin 1)) G (fun _ => 0) :=
    (lMoveEquiv_lineConj (G := G) (G' := S) rfl rfl).symm
  refine e1.trans (LMoveEquiv.trans ?_ e3)
  -- the stabilization
  set j := last (m + 1)
  have hval : ∀ (y : Equiv.Perm (Fin (m + 2).succ)) (x : Fin (m + 2).succ),
      (lineConj y x : ℕ) = if (y (finRotate _ x) : ℕ) = 0 then m + 2
        else (y (finRotate _ x) : ℕ) - 1 := fun y x => by
    simp only [lineConj, Equiv.Perm.mul_apply]
    exact val_prevLine _
  have hsucc : ∀ i : Fin (m + 2), finRotate _ (Fin.castSucc i) = i.succ := fun i => Fin.ext (by
    rw [coe_finRotate_eq, Fin.val_castSucc, Fin.val_succ, if_neg (by omega)])
  have hlast : finRotate _ (last (m + 2)) = 0 := finRotate_last
  refine LMoveEquiv.of_stabilization ⟨j, j.castSucc, j.succ, j.castSucc, Or.inr ⟨rfl, rfl⟩,
    ⟨j, Or.inl (Fin.succ_injective _ (by rw [succ_tailPerm _ hO, Fin.succ_last, hOl])), Or.inl ?_⟩,
    fun i => Fin.ext ?_, fun i => Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, fun _ => rfl, rfl⟩
  · simp [j, Fin.succAbove]
  all_goals
    have hj : (j : ℕ) = m + 1 := rfl
  · change (lineConj G.O _ : ℕ) = _
    have hi := i.isLt
    have ht := val_tailPerm hO i
    have htj : tO i = j ↔ i = j := by
      refine ⟨fun e => Fin.succ_injective _ (G.O.injective ?_), fun e => ?_⟩
      · rw [← succ_tailPerm _ hO, show tailPerm G.O i = j from e, Fin.succ_last, hOl]
      · rw [e]
        exact Fin.succ_injective _ (by rw [succ_tailPerm _ hO, Fin.succ_last, hOl])
    by_cases hij : i = j
    · subst hij
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last, hval, hlast, hO,
        show g'.O j = tO j from rfl, htj.2 rfl, splitRow, if_pos rfl]
      simp
    · have hlt : i < j := lt_of_le_of_ne (Fin.le_last i) hij
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hlt), hval, hsucc, ← ht,
        show g'.O i = tO i from rfl, splitRow, if_neg (htj.not.2 hij),
        if_pos (lt_of_le_of_ne (Fin.le_last _) (htj.not.2 hij))]
      simp [tO]
  · change (lineConj G.X _ : ℕ) = _
    have ht := val_tailPerm hY0 i
    rw [hYv] at ht
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at ht
      have hne' : tX j ≠ j := fun e => hX0 (Fin.ext (by
        rw [← ht, show tailPerm Y j = j from e, hj, Fin.val_last]))
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last, hval, hlast, ← ht,
        show g'.X j = tX j from rfl, splitRow, if_neg hne',
        if_pos (lt_of_le_of_ne (Fin.le_last _) hne')]
      simp [tX]
    · rw [if_neg hij] at ht
      have hlt : i < j := lt_of_le_of_ne (Fin.le_last i) hij
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hlt), hval, hsucc, ← ht,
        show g'.X i = tX i from rfl, splitRow]
      by_cases h1 : tX i = j
      · rw [if_pos h1, show tailPerm Y i = j from h1]
        simp
      · rw [if_neg h1, if_pos (lt_of_le_of_ne (Fin.le_last _) h1)]
        simp [tX]
  · change (lineConj G.O _ : ℕ) = _
    rw [hval, hsucc, Fin.succ_last, hOl]
    simp [j]
  · change (lineConj G.X _ : ℕ) = _
    rw [hval, hsucc, Fin.succ_last, hXl]
    simp

/-- **The exchanged block sum is the corner sum** with the merged diagram. -/
theorem isCornerSum_swapMarks_blockSum {o : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}
    {g : Diagram k} (hb₁ : (swapMarks G₁).IsBlockLeft) (hb₂ : (swapMarks G₂).IsBlockRight)
    (h0 : g.O 0 = 0) (hO : lineConj g.O = tailPerm G₂.O)
    (hX : lineConj g.X = tailPerm (G₂.X * Equiv.swap 0 (last k))) :
    (swapMarks (blockSum (swapMarks G₁) hb₂)).IsCornerSum G₁ g where
  O_last := hb₁
  O_zero := h0
  O_eq := by
    rw [hO]
    rfl
  X_eq := by
    rw [hX, show (cornerLine (0 : Fin k) : Fin (o + 1 + k)) = blockTop o k from
      Fin.ext (by rw [val_cornerLine, if_pos rfl, val_blockTop])]
    rfl

end Diagram

end Grid
