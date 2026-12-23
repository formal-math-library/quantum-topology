import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Destabilise
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.GridData
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Jog
import Canon.Lemmas.Links3.Proofs.Grid.Moves

/-!
# Jogs and stabilizations

The corners of a knot on a grid have a jog when one of its vertical segments joins two neighbouring
rows, in a column between those of the segments before and after it.  Then the diagram arises by an
official stabilization, whose new column is that of the segment; and every stabilization whose new
column is between the columns of the `O` and the `X` of the split row gives a jog.

## Main results

* `Published3.Links.GridJog.isJog_iff`: the jogs are the stabilizations with this condition.
* `Published3.Links.GridJog.exists_isStabilization`: a diagram with a jog is a stabilization.
-/

namespace Published3.Links.GridJog

open Grid Grid.Diagram Grid.RoundStair LowDimensionalTopology LowDimensionalTopology.GridPicture

variable {n : ℕ} {D : Grid.Diagram (n + 1)} {p : Fin (n + 1)}

/-- The columns and rows that the knot meets after the column `p`. -/
theorem columns_and_rows (hper : Function.minimalPeriod D.next p = n + 1) :
    gridColumns D (D.next p) n = 1 / 2 + (p : ℕ) ∧
      gridColumns D (D.next p) (n - 1) = 1 / 2 + (D.next.symm p : ℕ) ∧
      gridColumns D (D.next p) 0 = 1 / 2 + (D.next p : ℕ) ∧
      gridRows D (D.next p) n = 1 / 2 + (D.X p : ℕ) ∧
      gridRows D (D.next p) 0 = 1 / 2 + (D.O p : ℕ) := by
  have e : ∀ q : ℤ, (D.next ^ q) (D.next p) = (D.next ^ (q + 1)) p := fun q => by
    rw [zpow_add_one, Equiv.Perm.mul_apply]
  have h1 : (D.next ^ ((n : ℤ) + 1)) p = p := by
    simpa using (zpow_eq_iff hper (n + 1) 0).2 (by simp)
  have h2 : (D.next ^ ((n : ℤ) - 1 + 1)) p = D.next.symm p := by
    rw [Equiv.eq_symm_apply, ← next_zpow_add_one, sub_add_cancel, h1]
  simp only [gridColumns, gridRows, cornerX, cornerY, e, h1, h2]
  simp [X_next]

/-- The corner data from the column after `p` have a jog at `p` if and only if the diagram arises by
splitting a row of a smaller diagram and inserting the column `p` between the columns of the `O` and
of the `X` of this row. -/
theorem isJog_iff (hn : 2 ≤ n) (hper : Function.minimalPeriod D.next p = n + 1) :
    (∃ K, IsJog n K (gridColumns D (D.next p)) (gridRows D (D.next p))) ↔
      (D.next.symm p < p ∧ p < D.next p ∨ D.next p < p ∧ p < D.next.symm p) ∧
        ∃ (G : Grid.Diagram n) (j : Fin n) (rO rX : Fin (n + 1)), G.IsSplitAt j rO rX p D := by
  obtain ⟨c₁, c₂, c₃, r₁, r₂⟩ := columns_and_rows hper
  have hper' := minimalPeriod_eq_of_eq hper (D.next p)
  have hcol : Strictly (gridColumns D (D.next p) n) (gridColumns D (D.next p) (n - 1))
      (gridColumns D (D.next p) 0) ↔
        (D.next.symm p < p ∧ p < D.next p ∨ D.next p < p ∧ p < D.next.symm p) := by
    simp only [c₁, c₂, c₃, Strictly, add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt]
  have hrow : ∀ q : ℤ, Strictly (gridRows D (D.next p) q) (gridRows D (D.next p) n)
      (gridRows D (D.next p) 0) ↔ (D.X p < D.X ((D.next ^ q) (D.next p)) ∧
        D.X ((D.next ^ q) (D.next p)) < D.O p ∨ D.O p < D.X ((D.next ^ q) (D.next p)) ∧
          D.X ((D.next ^ q) (D.next p)) < D.X p) := fun q => by
    rw [r₁, r₂]
    simp only [gridRows, cornerY, Strictly, add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt]
  constructor
  · rintro ⟨K, h⟩
    refine ⟨hcol.1 h.between, ?_⟩
    have hadj : (D.X p : ℕ) = D.O p + 1 ∨ (D.O p : ℕ) = D.X p + 1 := by
      by_contra! hne
      have hne' : (D.O p : ℕ) ≠ D.X p := fun e => D.O_ne_X p (Fin.ext e)
      -- a row between the two rows is met at another step
      obtain ⟨r, hr⟩ : ∃ r, D.X p < r ∧ r < D.O p ∨ D.O p < r ∧ r < D.X p :=
        ⟨⟨min (D.X p : ℕ) (D.O p) + 1, by omega⟩, by simp only [Fin.lt_def]; omega⟩
      obtain ⟨k, hk⟩ := exists_zpow_eq hper' (D.X.symm r)
      have hq : D.X ((D.next ^ (k % (n + 1 : ℕ))) (D.next p)) = r := by
        rw [(zpow_eq_iff hper' _ k).2 (Int.mod_modEq k _).symm.dvd, hk, Equiv.apply_symm_apply]
      have h0 := Int.emod_nonneg k (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < (n + 1 : ℕ))
      have hq0 : k % (n + 1 : ℕ) ≠ 0 := fun e => by
        rw [e, zpow_zero, Equiv.Perm.one_apply, X_next] at hq
        simp [← hq] at hr
      have hqn : k % (n + 1 : ℕ) ≠ n := fun e => by
        have e' : (D.X ((D.next ^ (n : ℤ)) (D.next p)) : ℕ) = D.X p :=
          Nat.cast_injective (R := ℝ) (add_left_cancel r₁)
        rw [e, Fin.ext e'] at hq
        simp [← hq] at hr
      exact h.no_row (k % (n + 1 : ℕ)) (by omega) (by omega) ((hrow _).2 (by rwa [hq]))
    have hne : D.O.symm (D.X p) ≠ D.X.symm (D.O p) := fun e => by
      have e1 : D.next.symm p = D.O.symm (D.X p) := by
        rw [Equiv.symm_apply_eq]
        exact D.X.injective (by rw [X_next, Equiv.apply_symm_apply])
      have e2 : D.next p = D.X.symm (D.O p) := by rw [Equiv.eq_symm_apply, X_next]
      have := hcol.1 h.between
      rw [e1, e2, e] at this
      exact this.elim (fun h => lt_asymm h.1 h.2) fun h => lt_asymm h.1 h.2
    obtain ⟨G, j, -, hO, hX⟩ := GridMoves.exists_splitRow_of_adjacent D p hadj hne
    exact ⟨G, j, D.X p, D.O p, hO, hX, rfl, rfl⟩
  · rintro ⟨hb, G, j, rO, rX, hG⟩
    refine ⟨_, hn, isCorners_grid hper', hcol.2 hb, fun q _ _ hq => ?_⟩
    have hr := Links.GridMoves.rows_of_isSplitAt hG
    rw [hrow, hG.2.2.1, hG.2.2.2] at hq
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hq hr
    omega

/-- A diagram whose corner data have a jog arises by a stabilization. -/
theorem exists_isStabilization {i : Fin (n + 1)} (hper : Function.minimalPeriod D.next i = n + 1)
    {K : ℝ} (h : IsJog n K (gridColumns D i) (gridRows D i)) :
    ∃ G : Grid.Diagram n, G.IsStabilization D := by
  obtain ⟨p, rfl⟩ := D.next.surjective i
  have hper' := minimalPeriod_eq_of_eq hper p
  obtain ⟨-, G, j, rO, rX, hG⟩ := (isJog_iff h.two_le hper').1 ⟨K, h⟩
  exact ⟨G, (GridMoves.isStabilization_iff_exists_isSplitAt G D).2 ⟨j, rO, rX, p, hG⟩⟩

end Published3.Links.GridJog
