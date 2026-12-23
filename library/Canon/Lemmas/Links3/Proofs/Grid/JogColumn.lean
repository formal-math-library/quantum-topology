import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.JogColumn
import Canon.Lemmas.Links3.Proofs.Grid.Jog
import Canon.Published3.Grid.Symmetry

/-!
# Jogs between columns and stabilizations

The corners of a knot on a grid have a jog between columns when one of its horizontal segments
joins two neighbouring columns, in a row between those of the segments before and after it.  In the
transposed diagram this row is a column, and the jog is the new column of an official stabilization.

## Main results

* `Published3.Links.GridJog.exists_isStabilization_iff`: the smaller diagram of a stabilization
  with a given new column.
* `Published3.Links.GridJog.isJogColumn_iff`: the jogs between columns are the new columns of
  stabilizations of the transposed diagram that lie between their two neighbours on the knot.
-/

open Grid Grid.Diagram LowDimensionalTopology LowDimensionalTopology.GridMoves LowDimensionalTopology.GridPicture

namespace Published3.Links.GridJog

variable {n : ℕ} {D : Grid.Diagram (n + 1)} {p : Fin (n + 1)}

/-- If deleting the column `p` and merging the rows `j` and `j + 1` leaves one decoration of a kind
in every row, then that of the column `p` lies in one of the two merged rows. -/
theorem val_eq_or_of_injective {σ : Equiv.Perm (Fin (n + 1))} {j : Fin n}
    (h : Function.Injective fun c => j.predAbove (σ (p.succAbove c))) :
    (σ p : ℕ) = j ∨ (σ p : ℕ) = j + 1 := by
  by_contra! hp
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (x := σ.symm j.castSucc) (y := p) fun e =>
    hp.1 (by rw [← e, Equiv.apply_symm_apply, Fin.val_castSucc])
  obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq (x := σ.symm j.succ) (y := p) fun e =>
    hp.2 (by rw [← e, Equiv.apply_symm_apply, Fin.val_succ])
  have hcd : c = d := h (by simp [hc, hd])
  rw [← hcd, hc] at hd
  exact absurd (congrArg Fin.val (σ.symm.injective hd)) (by simp)

/-- A diagram arises by splitting a row and inserting the column `p` if and only if it is an
official stabilization of the diagram in which the column `p` is deleted and two adjacent rows are
merged. -/
theorem exists_isStabilization_iff :
    (∃ (G : Grid.Diagram n) (j : Fin n), G.IsStabilization D ∧ ∀ c,
        G.O c = j.predAbove (D.O (p.succAbove c)) ∧ G.X c = j.predAbove (D.X (p.succAbove c))) ↔
      ∃ (G : Grid.Diagram n) (j : Fin n) (rO rX : Fin (n + 1)), G.IsSplitAt j rO rX p D := by
  constructor
  · rintro ⟨G, j, -, h⟩
    have hO := val_eq_or_of_injective (σ := D.O) (p := p) (j := j) (by
      simpa only [← (h _).1] using G.O.injective)
    have hX := val_eq_or_of_injective (σ := D.X) (p := p) (j := j) (by
      simpa only [← (h _).2] using G.X.injective)
    have hne : (D.O p : ℕ) ≠ D.X p := fun e => D.O_ne_X p (Fin.ext e)
    obtain ⟨H, j', -, hO', hX'⟩ := exists_splitRow_of_adjacent D p (by omega) fun e => by
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (x := D.O.symm (D.X p)) (y := p) fun e' =>
        D.O_ne_X p (by conv_lhs => rw [← e', Equiv.apply_symm_apply])
      refine G.O_ne_X c (Fin.ext ?_)
      rw [(h c).1, (h c).2, hc, Equiv.apply_symm_apply, e, Equiv.apply_symm_apply,
        val_predAbove_eq_ite, val_predAbove_eq_ite]
      split_ifs <;> omega
    exact ⟨H, j', D.X p, D.O p, hO', hX', rfl, rfl⟩
  · rintro ⟨G, j, rO, rX, h⟩
    have hr := Links.GridMoves.rows_of_isSplitAt h
    refine ⟨G, j, (Links.GridMoves.isStabilization_iff_exists_isSplitAt G D).2 ⟨j, rO, rX, p, h⟩,
      fun c => ?_⟩
    have key : ∀ t : Fin (n + 1), t = j.castSucc ∨ t = j.succ →
        ∀ r, r = j.predAbove (splitRow j t r) := fun t ht r => by
      apply Fin.ext
      simp only [splitRow, val_predAbove_eq_ite, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ,
        Fin.ext_iff, Fin.lt_def] at ht ⊢
      split_ifs <;> omega
    rw [h.1, h.2.1]
    exact ⟨key _ (by tauto) _, key _ (by tauto) _⟩

/-- The corner data from the column after `p` have a jog between columns at the `X` of `p` if and
only if the row of this `X` is the new column of an official stabilization of the transposed
diagram, between the rows that the knot meets before and after it. -/
theorem isJogColumn_iff (hn : 2 ≤ n) (hper : Function.minimalPeriod D.next p = n + 1) :
    (∃ K, IsJogColumn n K (gridColumns D (D.next p)) (gridRows D (D.next p))) ↔
      (D.X (D.next.symm p) < D.X p ∧ D.X p < D.O p ∨ D.O p < D.X p ∧ D.X p < D.X (D.next.symm p)) ∧
        ∃ (G : Grid.Diagram n) (j : Fin n), G.IsStabilization (Published3.Grid.transpose D) ∧
          ∀ r, G.O r = j.predAbove (D.O.symm ((D.X p).succAbove r)) ∧
            G.X r = j.predAbove (D.X.symm ((D.X p).succAbove r)) := by
  have hper' : Function.minimalPeriod D.halfTurn.next (D.X p) = n + 1 := by
    have hp : D.X p = D.O (D.next.symm p) := by rw [← X_next, Equiv.apply_symm_apply]
    rw [hp, minimalPeriod_halfTurn_next]
    exact minimalPeriod_eq_of_eq (n := n + 1) hper _
  have hs : ∀ c, D.halfTurn.next.symm (D.X c) = D.X (D.next.symm c) := fun c => rfl
  have hn' : D.halfTurn.next (D.X p) = D.X (D.next p) := by
    rw [← Equiv.eq_symm_apply, hs, Equiv.symm_apply_apply]
  have key := isJog_iff hn hper'
  rw [hn', hs, (gridColumns_halfTurn D _).1, (gridColumns_halfTurn D _).2, X_next,
    ← exists_isStabilization_iff] at key
  have hab := isCorners_grid (minimalPeriod_eq_of_eq hper (D.next p))
  have ha : gridColumns D (D.next p) (0 - 1) = gridColumns D (D.next p) n := by
    rw [← hab.periodic_fst]
    congr 1
    push_cast
    ring
  have hJ : (∃ K, IsJogColumn n K (gridColumns D (D.next p)) (gridRows D (D.next p))) ↔
      ∃ K, IsJog n K (gridRows D (D.next p)) fun q => gridColumns D (D.next p) (q - 1) := by
    refine ⟨fun ⟨K, h⟩ => ⟨K, hn, h.corners.symm, h.between, fun q _ _ => ?_⟩,
      fun ⟨K, h⟩ => ⟨_, hn, hab, h.between, fun q _ _ => ?_⟩⟩
    · rw [ha]
      exact h.no_col (q - 1) (by omega) (by omega)
    · simpa only [ha, add_sub_cancel_right] using h.no_row (q + 1) (by omega) (by omega)
  have hex : ∀ {G : Grid.Diagram n} {E : Grid.Diagram (n + 1)}, G.IsStabilization E →
      (Published3.Grid.exchange G).IsStabilization (Published3.Grid.exchange E) :=
    fun ⟨j, p, rO, rX, h, hO, hX, hpO, hpX⟩ =>
      ⟨j, p, rX, rO, h.symm.imp And.symm And.symm, hX, hO, hpX, hpO⟩
  exact (hJ.trans key).trans (and_congr_right fun _ =>
    ⟨fun ⟨G, j, hG, h⟩ => ⟨Published3.Grid.exchange G, j, hex hG, fun r => (h r).symm⟩,
      fun ⟨G, j, hG, h⟩ => ⟨Published3.Grid.exchange G, j, hex hG, fun r => (h r).symm⟩⟩)

end Published3.Links.GridJog
