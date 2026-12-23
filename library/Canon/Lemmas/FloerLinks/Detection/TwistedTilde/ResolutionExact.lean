/-
An exact resolution at all blocks has an exact crossing choice.
-/
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.Exact

/-!
# Exactness through the resolution at the blocks

In a family of matrix factorisations whose resolution squares to zero, one resolution step adds to
the crossing choice a contractible summand.  Hence, if the resolution at all blocks is exact, so
is the value of the family at the crossing choice.  No grading is used, so this applies to the
families of twisted weights.

## Main results

* `FloerLinks.Detection.isExactMatrix_value_of_res`: one step.
* `FloerLinks.Detection.isExactMatrix_value_of_total`: all blocks.
-/

open Matrix MvPolynomial Dowlin Dowlin.Family Function

namespace FloerLinks.Detection

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : Family R m ι} {κ : R}

/-- The off-diagonal homotopy of a pair of opposite copies joined by one. -/
theorem pair_homotopy (B : Matrix ι ι R) :
    fromBlocks B 1 0 (-B) * fromBlocks 0 0 1 0 + fromBlocks 0 0 1 0 * fromBlocks B 1 0 (-B) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := by
  simp [fromBlocks_multiply, fromBlocks_add]

/-- **One resolution step**: an exact resolution at a block has an exact crossing choice. -/
theorem isExactMatrix_value_of_res (hω : F.totalOmega κ = 0) (j : Fin m) (c : Fin m → Bool)
    (h : IsExactMatrix ((F.res κ j (c j)).value κ c)) : IsExactMatrix (F.value κ c) := by
  have hsq : (F.res κ j (c j)).value κ c * (F.res κ j (c j)).value κ c = 0 := by
    rw [value_mul_self, totalOmega_res, hω, zero_smul]
  have he := F.map_eval_evalMat κ c j (c j)
  obtain ⟨W, hW⟩ : ∃ W, W = (F.res κ j (c j)).value κ c := ⟨_, rfl⟩
  have hblocks : ∀ (p q : Fin 3 × ι), W p q = ((F.slotMatrix κ j c (c j) p.1 q.1).map
      (eval ((F.res κ j (c j)).valuePoint κ c))) p.2 q.2 := fun p q => by
    rw [hW]; rfl
  rw [← hW] at hsq h
  set E := (F.edgeMap κ j c).map (eval ((F.res κ j (c j)).valuePoint κ c)) with hEdef
  cases hs : c j
  · rw [hs] at hblocks he
    have hcf : update c j false = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c false).map (eval ((F.res κ j false).valuePoint κ c)) =
        F.value κ c := by rw [he false, hcf]
    have hM : W.submatrix (slotSplitFalse ι).symm (slotSplitFalse ι).symm =
        fromBlocks (F.value κ c) (Matrix.fromCols 0 E) 0
          (fromBlocks (F.value κ (update c j true)) 1 0 (-F.value κ (update c j true))) := by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x | x <;> rcases y with y | y | y <;>
        simp [slotSplitFalse, hblocks, slotMatrix, E, hs, ← he true, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j false).valuePoint κ c))]
    have hsq' : W.submatrix (slotSplitFalse ι).symm (slotSplitFalse ι).symm *
        W.submatrix (slotSplitFalse ι).symm (slotSplitFalse ι).symm = 0 := by
      rw [Matrix.submatrix_mul_equiv, hsq]
      rfl
    have h' := h.submatrix_equiv (slotSplitFalse ι).symm
    rw [hM] at h' hsq'
    rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hsq'
    exact h'.of_fromBlocks_left (pair_homotopy _) hsq'.2.1
  · rw [hs] at hblocks he
    have hct : update c j true = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c true).map (eval ((F.res κ j true).valuePoint κ c)) =
        F.value κ c := by rw [he true, hct]
    have hM : W.submatrix (slotSplitTrue ι).symm (slotSplitTrue ι).symm =
        fromBlocks (fromBlocks (-F.value κ (update c j false)) 1 0 (F.value κ (update c j false)))
          (Matrix.fromRows E 0) 0 (F.value κ c) := by
      refine Matrix.ext fun x y => ?_
      rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
        simp [slotSplitTrue, hblocks, slotMatrix, E, hs, ← he false, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j true).valuePoint κ c))]
    have hsq' : W.submatrix (slotSplitTrue ι).symm (slotSplitTrue ι).symm *
        W.submatrix (slotSplitTrue ι).symm (slotSplitTrue ι).symm = 0 := by
      rw [Matrix.submatrix_mul_equiv, hsq]
      rfl
    have h' := h.submatrix_equiv (slotSplitTrue ι).symm
    rw [hM] at h' hsq'
    rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hsq'
    refine h'.of_fromBlocks_right (h := fromBlocks 0 0 1 0) ?_ hsq'.2.1
    simpa using pair_homotopy (-F.value κ (update c j false))

/-- The resolution of the first blocks has square zero and, when exact, an exact crossing
choice. -/
theorem isExactMatrix_value_of_resUpTo (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool) :
    ∀ k (hk : k ≤ m), (F.resUpTo κ crossing k hk).totalOmega κ = 0 ∧
      (IsExactMatrix ((F.resUpTo κ crossing k hk).value κ crossing) →
        IsExactMatrix (F.value κ crossing))
  | 0, _ => ⟨hω, fun h => by
      have h' := h.submatrix_equiv (Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm
      exact h'⟩
  | k + 1, hk => by
    obtain ⟨hωk, ih⟩ := isExactMatrix_value_of_resUpTo hω crossing k (Nat.le_of_succ_le hk)
    refine ⟨((F.resUpTo κ crossing k _).totalOmega_res κ ⟨k, hk⟩ (crossing ⟨k, hk⟩)).trans hωk,
      fun h => ih (isExactMatrix_value_of_res hωk ⟨k, hk⟩ crossing ?_)⟩
    refine (congrArg IsExactMatrix (Matrix.ext fun x y => ?_)).mp
      (h.submatrix_equiv (slotsEquiv k ι))
    show eval _ (((F.resUpTo κ crossing k _).res κ ⟨k, hk⟩ (crossing ⟨k, hk⟩)).mat crossing
      ((slotsEquiv k ι).symm (slotsEquiv k ι x)) ((slotsEquiv k ι).symm (slotsEquiv k ι y))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

/-- **An exact resolution at all blocks has an exact crossing choice.** -/
theorem isExactMatrix_value_of_total (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool)
    (h : IsExactMatrix (F.total κ crossing)) : IsExactMatrix (F.value κ crossing) := by
  refine (isExactMatrix_value_of_resUpTo hω crossing m le_rfl).2 ?_
  have h0 : (F.resUpTo κ crossing m le_rfl).valuePoint κ crossing = 0 := funext fun i => by
    simp [valuePoint, slope_resUpTo]
  rwa [value, h0, eval_zero]

end FloerLinks.Detection
