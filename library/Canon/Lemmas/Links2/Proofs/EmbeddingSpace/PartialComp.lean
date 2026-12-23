import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Append
import Canon.Lemmas.Links2.Proofs.EmbeddingSpace.HalfPlane
import Canon.Published2.EmbeddingSpace.PartialComp

/-!
# A family of discs inserted in the first disc of another

The proofs insert a family of `n` discs in the first disc of a family of `m + 1` discs. This is the
official partial composition at the first disc; the proofs number the inserted discs first and the
other `m` discs after them.

## Main result

* `Published2.Links.EmbeddingSpace.halfPlaneHomeomorph_appendEmb`
-/

open FactorizationHomology.Bridge HalfPlane

noncomputable section

namespace Published2.Links.EmbeddingSpace

variable {m n : ℕ}

/-- The numbering of the discs after the insertion: first the `n` inserted discs in their order,
then the other `m` discs in their order. -/
def insertedFirst (m n : ℕ) : Fin (m + n) ≃ {i : Fin (m + 1) // i ≠ 0} ⊕ Fin n :=
  (finCongr (add_comm m n)).trans (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (finSuccAboveEquiv 0) (Equiv.refl _))))

theorem val_front : ∀ {n : ℕ} (i : Fin n), (front (m := m) i : ℕ) = i
  | 0, i => i.elim0
  | _ + 1, i => by
    refine Fin.cases rfl (fun j => ?_) i
    exact congrArg (· + 1) (val_front j)

theorem val_back : ∀ {n : ℕ} (j : Fin m), (back (n := n) j : ℕ) = n + j
  | 0, j => (zero_add _).symm
  | n + 1, j => (congrArg (· + 1) (val_back (n := n) j)).trans (by ring)

theorem insertedFirst_front (i : Fin n) : insertedFirst m n (front i) = .inr i := by
  have h : finCongr (add_comm m n) (front i) = finSumFinEquiv (.inl i) :=
    Fin.ext (by simp [val_front])
  simp [insertedFirst, h]

theorem insertedFirst_back (j : Fin m) :
    insertedFirst m n (back j) = .inl ⟨j.succ, j.succ_ne_zero⟩ := by
  have h : finCongr (add_comm m n) (back j) = finSumFinEquiv (.inr j) :=
    Fin.ext (by simp [val_back])
  simp [insertedFirst, h, finSuccAboveEquiv_apply]

/-- **Inserted discs.**  The family of the proofs in which `g` is inserted in the first disc of `e`
is the official partial composition at the first disc, renumbered so that the inserted discs come
first. -/
theorem halfPlaneHomeomorph_appendEmb (e : Emb (Fin (m + 1))) (g : Emb (Fin n)) :
    halfPlaneHomeomorph _ (appendEmb m n (e, g)) =
      EmbeddingSpace.select (insertedFirst m n).toEmbedding (EmbeddingSpace.partialComp 0
        (halfPlaneHomeomorph _ e, halfPlaneHomeomorph _ g)) := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨p, z⟩ => ?_)
  revert p
  refine forall_append (fun i => ?_) fun j => ?_
  · change _ = (EmbeddingSpace.partialComp 0 (halfPlaneHomeomorph _ e, halfPlaneHomeomorph _ g)).1
      (insertedFirst m n (front i), z)
    rw [insertedFirst_front, halfPlaneHomeomorph_apply, appendEmb_front]
    change _ = realDisc (toDisc (e.1 (0, realDisc.symm (realDisc _))))
    rw [Homeomorph.symm_apply_apply]
  · change _ = (EmbeddingSpace.partialComp 0 (halfPlaneHomeomorph _ e, halfPlaneHomeomorph _ g)).1
      (insertedFirst m n (back j), z)
    rw [insertedFirst_back, halfPlaneHomeomorph_apply, appendEmb_back]
    rfl

end Published2.Links.EmbeddingSpace

end
