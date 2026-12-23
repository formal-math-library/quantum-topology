/-
The class of the hat complex is unique for every grid diagram.
-/
import Canon.Lemmas.Grid.HatTauInvariant

/-!
# The homology of `Ĉ(G)` has one class

The differential of `C⁻(G)` does not see the `X`s.  With every `X` put in the row after the `O` of
its column the diagram is one of the unknot: it is destabilized, one row after another, to the
diagram of grid number two.  So any two cycles of `Ĉ(G)` that do not bound are homologous
(`Grid.Diagram.hasUniqueHatClass`).
-/

namespace Grid

namespace Diagram

/-- The diagram with the `O`s of a permutation and every `X` in the following row. -/
def shifted {m : ℕ} (e : Equiv.Perm (Fin (m + 2))) : Diagram (m + 2) where
  O := e
  X := finRotate (m + 2) * e
  O_ne_X i := by
    rw [Equiv.Perm.mul_apply, finRotate_apply]
    simp

/-- The shifted diagrams are joined by moves with the diagram of the unknot of grid number two. -/
theorem shifted_lMoveEquiv : ∀ {m : ℕ} (e : Equiv.Perm (Fin (m + 2))),
    (shifted e).LMoveEquiv (fun _ => (0 : Fin 1)) unknotTwo fun _ => 0 := by
  intro m
  induction m with
  | zero =>
    intro e
    rcases perm_fin_two e with rfl | rfl
    · rw [show shifted (1 : Equiv.Perm (Fin (0 + 2))) = unknotTwo by
        simp only [shifted, unknotTwo, Diagram.mk.injEq, true_and]
        decide +kernel]
      exact LMoveEquiv.refl _ _
    · exact Move.lMoveEquiv (Move.cyclicPermutation (by decide +kernel))
  | succ m ih =>
    intro e
    set p := e.symm 0 with hp
    have hne : ∀ i, e (p.succAbove i) ≠ 0 := fun i h =>
      p.succAbove_ne i (e.injective (h.trans (by simp [hp])))
    let f : Equiv.Perm (Fin (m + 2)) := Equiv.ofBijective (fun i => (e (p.succAbove i)).pred (hne i))
      (Finite.injective_iff_bijective.1 fun i j h => by simpa using h)
    have hf : ∀ i, (f i).succ = e (p.succAbove i) := fun i => Fin.succ_pred _ (hne i)
    refine LMoveEquiv.trans (LMoveEquiv.symm (Move.lMoveEquiv (Move.stabilization
      (G := shifted f) (G' := shifted e)
      ⟨0, p, (0 : Fin (m + 2)).succ, (0 : Fin (m + 2)).castSucc, Or.inr ⟨rfl, rfl⟩,
        fun i => ?_, fun i => ?_, ?_, ?_⟩))) (ih f)
    · change e _ = splitRow 0 _ (f i)
      rw [← hf, splitRow]
      split_ifs with h h' <;> simp_all
    · change finRotate (m + 3) (e _) = splitRow 0 _ (finRotate (m + 2) (f i))
      rw [← hf, splitRow]
      ext
      split_ifs with h h'
      · rw [finRotate_apply, Fin.ext_iff, Fin.val_add_one] at h
        rw [finRotate_apply, Fin.val_add_one]
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_succ, Fin.val_zero, Fin.val_castSucc] at h ⊢
        split_ifs at h ⊢ <;> omega
      · simp at h'
      · rw [finRotate_apply, finRotate_apply, Fin.val_add_one]
        rw [finRotate_apply, Fin.ext_iff, Fin.val_add_one] at h
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_succ, Fin.val_zero, Fin.val_add_one] at h ⊢
        split_ifs at h ⊢ <;> omega
    · change e p = _
      simp [hp]
    · change finRotate (m + 3) (e p) = _
      simp [hp]

/-- Any two columns of a shifted diagram lie on one component. -/
theorem shifted_comp_eq {m : ℕ} (e : Equiv.Perm (Fin (m + 2))) (i j : Fin (m + 2)) :
    (shifted e).comp i = (shifted e).comp j := by
  have h : (shifted e).next = e⁻¹ * (finRotate (m + 2))⁻¹ * (e⁻¹)⁻¹ := by
    rw [next, shifted, mul_inv_rev, inv_inv]
  refine Quotient.sound ?_
  change ((shifted e).next).SameCycle i j
  have hc := (isCycle_finRotate (n := m)).inv.sameCycle (x := e i) (y := e j) (by simp) (by simp)
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, ?_⟩
  rw [h, conj_zpow, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk]
  exact e.symm_apply_apply j

/-- **The class of `Ĉ(G)` is unique**: any two chains that are cycles and not boundaries modulo
`U_i` differ by a boundary modulo `U_i`. -/
theorem hasUniqueHatClass {m : ℕ} (G : Diagram (m + 2)) (i : Fin (m + 2)) :
    G.HasUniqueHatClass i :=
  ((hat_iff_of_lMoveEquiv (shifted_lMoveEquiv G.O) (shifted_comp_eq G.O) (by decide) i 0).2.2
    (unknotTwo_hasUniqueHatClass 0) : (shifted G.O).HasUniqueHatClass i)

end Diagram

end Grid
