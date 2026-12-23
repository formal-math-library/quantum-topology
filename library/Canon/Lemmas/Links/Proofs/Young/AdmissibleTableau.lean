import Canon.Lemmas.Hecke.Bead.LabelsBlocks
import Canon.Lemmas.Links.Proofs.Hecke.BeadPath
import Canon.Published.Young.BetaSet

/-!
# The bead paths to a diagram and its admissible standard tableaux

The paths of `k` beads on a circle with `k + K` places that end at the configuration of a diagram
`μ`, `HeckeAlgebraB.Bead.Fiber μ`, are the `(k, k + K)`-admissible standard tableaux of shape `μ`,
`Published.Young.AdmissibleTableau`. The configuration after `j` moves is that of the shape of the
numbers `0, …, j - 1`, and the move that adds the cell with the number `i` starts at the place of
its content, shifted by `k - 1`.

This is so for all `k` and `K` but one pair: a single bead on a circle with one place (`k = 1` and
`K = 0`) cannot move, but every row has an admissible standard tableau.

## Main definitions

* `Published.Links.AdmissibleTableau.equiv`: the bijection.

## Main results

* `Published.Links.AdmissibleTableau.beads_equiv`: the configurations along a path are those of the
  shapes of its tableau.
* `Published.Links.AdmissibleTableau.equiv_apply_val`: the places from which the beads move.
* `Published.Links.AdmissibleTableau.exists_label`: other diagrams have no admissible tableaux.
* `Published.Links.AdmissibleTableau.isEmpty_fiber`: the exception.
-/

namespace Published.Links.AdmissibleTableau

open HeckeAlgebraB.Bead KazhdanWenzl YoungDiagram Young BeadPath

variable {k K n : ℕ} {μ : YoungDiagram}

/-- **Bead paths are admissible standard tableaux.** For an alcove diagram `μ`, the standard
tableaux `Published.Young.AdmissibleTableau` of shape `μ` are the paths
`HeckeAlgebraB.Bead.Fiber μ`, unless `k = 1` and `K = 0`. -/
noncomputable def equiv (h : k ≠ 1 ∨ K ≠ 0) (μ : Alc k (k + K) n) :
    AdmissibleTableau k (k + K) μ.1.1 n ≃ Fiber μ :=
  Equiv.ofBijective (fun t => ⟨path h t, finish_path h t⟩) <| by
    refine ⟨fun t u e => eq_of_heq (Sigma.mk.inj (path_injective h (a₁ := ⟨_, t⟩) (a₂ := ⟨_, u⟩)
      (congrArg Subtype.val e))).2, fun p => ?_⟩
    obtain ⟨⟨ν, t⟩, ht⟩ := path_surjective h p.1
    have hν := t.2 n le_rfl
    rw [truncatedShape_self, isWenzlDiagram_iff] at hν
    obtain rfl : ν = μ.1.1 := hν.eq_of_betaSet_eq (isAlcove_label μ)
      ((truncatedShape_self t.1 ▸ card_truncatedShape t.1 le_rfl).trans μ.1.2.1.symm)
      ((finish_path h t).symm.trans ((congrArg Path.finish ht).trans p.2))
    exact ⟨t, Subtype.ext ht⟩

/-- The bead that moves when the cell with the number `i` is added starts at the place of the
content of this cell, shifted by `k - 1`. -/
theorem equiv_apply_val (h : k ≠ 1 ∨ K ≠ 0) (μ : Alc k (k + K) n)
    (t : AdmissibleTableau k (k + K) μ.1.1 n) (i : Fin n) :
    (equiv h μ t).1.1 i = ((content (t.1.1.symm i) + k - 1 : ℤ) : ZMod (k + K)) := rfl

/-- **The configurations along a path.** After `j` moves along the path
`HeckeAlgebraB.Bead.Fiber` of an admissible standard tableau `Published.Young.AdmissibleTableau`,
the beads are on the runners of the shape of its numbers `0, …, j - 1`. -/
theorem beads_equiv (h : k ≠ 1 ∨ K ≠ 0) (μ : Alc k (k + K) n)
    (t : AdmissibleTableau k (k + K) μ.1.1 n) {j : ℕ} (hj : j ≤ n) :
    beads k (equiv h μ t).1.1 j = beadRunners (k + K) k (truncatedShape t.1 j) :=
  (beads_word h t.2 j hj).trans Finset.image_image.symm

/-- The shapes of all admissible standard tableaux `Published.Young.AdmissibleTableau` are alcove
diagrams, for which there are the paths `HeckeAlgebraB.Bead.Fiber`. -/
theorem exists_label {r : ℕ} (t : AdmissibleTableau k r μ n) :
    ∃ (K : ℕ) (ν : Alc k (k + K) n), r = k + K ∧ ν.1.1 = μ := by
  have h := t.2 n le_rfl
  rw [truncatedShape_self] at h
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le
    (show k ≤ r by have := h.2; have := μ.rowLen_anti 0 (k - 1) (Nat.zero_le _); omega)
  exact ⟨K, Alc.ofIsAlcove ((isWenzlDiagram_iff.1 h).mono (Nat.add_sub_cancel_left k K).ge)
    (truncatedShape_self t.1 ▸ card_truncatedShape t.1 le_rfl), rfl, rfl⟩

/-- A single bead on a circle with one place cannot move, so that there are no paths
`HeckeAlgebraB.Bead.Fiber` to a row with cells for `k = 1` and `K = 0`, but the row has an
admissible standard tableau `Published.Young.AdmissibleTableau`. -/
theorem isEmpty_fiber (μ : Alc 1 (1 + 0) (n + 1)) :
    IsEmpty (Fiber μ) ∧ Nonempty (AdmissibleTableau 1 (1 + 0) μ.1.1 (n + 1)) := by
  refine ⟨⟨fun p => ?_⟩, ?_⟩
  · have : Subsingleton (ZMod (1 + 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact (p.1.2 0).2 (by rw [Subsingleton.elim (p.1.1 0 + 1) (p.1.1 0)]; exact (p.1.2 0).1)
  · have hμ : rowDiagram (n + 1) = μ.1.1 := by
      have h := sum_rowLen μ.1.2.2
      rw [Finset.sum_range_one, μ.1.2.1] at h
      refine (eq_of_le_of_card_le (fun c hc => mem_rowDiagram.2 ?_)
        (by rw [card_rowDiagram, μ.1.2.1])).symm
      exact ⟨Nat.lt_one_iff.1 (μ.fst_lt hc),
        h ▸ mem_iff_lt_rowLen.1 (μ.1.1.up_left_mem (Nat.zero_le _) le_rfl hc)⟩
    obtain ⟨t, ht⟩ := exists_standardTableau (fun j : Fin (n + 1 + 1) => rowDiagram j)
      (fun i j hij c hc => mem_rowDiagram.2
        ((mem_rowDiagram.1 hc).imp_right fun h => h.trans_le hij)) (fun j => card_rowDiagram j) hμ
    refine ⟨t, fun j hj => ?_⟩
    rw [ht ⟨j, Nat.lt_succ_of_le hj⟩]
    refine ⟨not_lt.1 fun h => ?_, le_rfl⟩
    exact absurd (mem_rowDiagram.1 (mem_iff_lt_colLen.2 h)).1 one_ne_zero

end Published.Links.AdmissibleTableau
