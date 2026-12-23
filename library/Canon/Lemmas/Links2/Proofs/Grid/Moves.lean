import Canon.Grid.Moves
import Canon.Lemmas.Grid.StabilizationDefs
import Canon.Lemmas.Grid.StabilizationSlide

/-!
# Commutations of columns and stabilizations next to an `X` are official grid moves

The proofs about grid diagrams treat commutations of columns and stabilizations whose new column
stands next to the `X` of the split row.  The official moves are `Grid.Diagram.IsCommutation`, of
columns or of rows, and `Grid.Diagram.IsStabilization`, with the new column at any position.

## Main results

* `isColumnCommutation_iff`: the commutations of columns are the official commutations that permute
  the columns.
* `isCommutation_iff_isColumnCommutation`: a commutation is a commutation of columns, of the
  diagrams or of their mirror images in the diagonal.
* `stabX_iff`, `isStabilizationX_iff_exists_stabX`: the stabilizations next to an `X` are the
  official ones in which the new column touches the column of the `X` of the split row.
* `eqvGen_move_iff`: together with the official cyclic permutations and commutations, they connect
  the same diagrams as all official grid moves.
-/

open Equiv

namespace Published2.Links.GridMoves

variable {n : ℕ}

/-! ### Commutations -/

/-- The mirror image of a grid diagram in the diagonal: rows and columns exchange their roles. -/
def flip (G : Grid.Diagram n) : Grid.Diagram n where
  O := G.O.symm
  X := G.X.symm
  O_ne_X i h := G.O_ne_X (G.O.symm i) (by rw [apply_symm_apply, h, apply_symm_apply])

/-- A commutation of columns permutes the columns, and an official commutation that permutes the
columns is a commutation of columns: the two notions agree for all pairs of grid diagrams with the
same columns in some order. -/
theorem isColumnCommutation_iff {G G' : Grid.Diagram n} :
    G.IsColumnCommutation G' ↔
      G.IsCommutation G' ∧ ∃ σ : Perm (Fin n), G'.O = G.O * σ ∧ G'.X = G.X * σ := by
  refine ⟨fun h => ⟨Or.inl h, ?_⟩, ?_⟩
  · obtain ⟨i, j, -, -, -, hO, hX⟩ := h
    exact ⟨swap i j, hO, hX⟩
  · rintro ⟨h | ⟨i, j, hij, -, harc, hO, hX⟩, σ, hO', hX'⟩
    · exact h
    · exfalso
      have h1 : σ (G.O.symm i) = G.O.symm j := by
        rw [← G.O.apply_eq_iff_eq, ← Perm.mul_apply, ← hO', hO]
        simp
      have h2 : σ (G.O.symm i) = G.X.symm (swap i j (G.X (G.O.symm i))) := by
        rw [← G.X.apply_eq_iff_eq, ← Perm.mul_apply, ← hX', hX]
        simp
      have h3 : G.X (G.O.symm i) ≠ i := fun h => G.O_ne_X (G.O.symm i) (by rw [apply_symm_apply, h])
      by_cases h4 : G.X (G.O.symm i) = j
      · have h5 : G.X.symm j = G.O.symm i := by rw [← h4, symm_apply_apply]
        rw [h5] at harc
        simp only [Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def] at harc
        omega
      · rw [swap_apply_of_ne_of_ne h3 h4, symm_apply_apply, h1] at h2
        exact hij.ne (G.O.symm.injective h2).symm

/-- An official commutation is a commutation of columns of the diagrams or of their mirror images in
the diagonal, for all pairs of grid diagrams. -/
theorem isCommutation_iff_isColumnCommutation {G G' : Grid.Diagram n} :
    G.IsCommutation G' ↔ G.IsColumnCommutation G' ∨ (flip G).IsColumnCommutation (flip G') := by
  refine or_congr Iff.rfl (exists_congr fun i => exists_congr fun j => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_)
  have key : ∀ σ τ : Perm (Fin n), τ = swap i j * σ ↔ τ.symm = σ.symm * swap i j := fun σ τ => by
    change _ ↔ τ⁻¹ = σ⁻¹ * swap i j
    rw [← inv_inj, mul_inv_rev, swap_inv]
  exact and_congr (key _ _) (key _ _)

/-! ### Stabilizations -/

/-- A stabilization next to an `X`, with its data, is an official stabilization with the same data
whose new column `p` is the left or the right neighbour of the column of the `X` of the split
row. -/
theorem stabX_iff {G : Grid.Diagram n} {G' : Grid.Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)} :
    G.StabX G' j p rO rX ↔
      (((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
        (∀ i, G'.O (p.succAbove i) = Grid.Diagram.splitRow j rO (G.O i)) ∧
        (∀ i, G'.X (p.succAbove i) = Grid.Diagram.splitRow j rX (G.X i)) ∧
        G'.O p = rX ∧ G'.X p = rO) ∧
      (p = (G.X.symm j).castSucc ∨ p = (G.X.symm j).succ) :=
  ⟨fun h => ⟨⟨h.rows, h.O_succAbove, h.X_succAbove, h.O_new, h.X_new⟩, h.col⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩⟩

/-- The two descriptions of a stabilization next to an `X` agree: `IsStabilizationX` says that there
are data with `StabX`, for all grid diagrams of grid numbers `n` and `n + 1`. -/
theorem isStabilizationX_iff_exists_stabX {G : Grid.Diagram n} {G' : Grid.Diagram (n + 1)} :
    G.IsStabilizationX G' ↔
      ∃ (j : Fin n) (p rO rX : Fin (n + 1)), G.StabX G' j p rO rX := by
  refine exists_congr fun j => exists_congr fun p => exists_congr fun rO => exists_congr fun rX =>
    ⟨fun ⟨hr, ⟨c, hc, hp⟩, hO, hX, hOp, hXp⟩ => ⟨hr, ?_, hO, hX, hOp, hXp⟩,
      fun h => ⟨h.rows, ⟨G.X.symm j, apply_symm_apply _ _, ?_⟩, h.O_succAbove, h.X_succAbove,
        h.O_new, h.X_new⟩⟩
  · have hc' : G.X.symm j = c := by rw [← hc, symm_apply_apply]
    rw [hc', Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    rcases Fin.castSucc_lt_or_lt_succ p c with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] at hp
      rw [Fin.lt_def, Fin.val_castSucc] at h
      omega
    · rw [Fin.succAbove_of_lt_succ _ _ h, Fin.val_succ] at hp
      rw [Fin.lt_def, Fin.val_succ] at h
      omega
  · rcases h.col with h | h
    · rw [h, Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ]
      exact Or.inl rfl
    · rw [h, Fin.succAbove_succ_self, Fin.val_castSucc, Fin.val_succ]
      exact Or.inr rfl

/-- The grid moves that the proofs treat, apart from destabilizations: the official cyclic
permutations and commutations, and the stabilizations next to an `X`. -/
inductive MoveX : (k : ℕ) × Grid.Diagram k → (k : ℕ) × Grid.Diagram k → Prop
  | cyclicPermutation {k : ℕ} {G G' : Grid.Diagram k} (h : G.IsCyclicPermutation G') :
      MoveX ⟨k, G⟩ ⟨k, G'⟩
  | commutation {k : ℕ} {G G' : Grid.Diagram k} (h : G.IsCommutation G') : MoveX ⟨k, G⟩ ⟨k, G'⟩
  | stabilization {k : ℕ} {G : Grid.Diagram k} {G' : Grid.Diagram (k + 1)}
      (h : G.IsStabilizationX G') : MoveX ⟨k, G⟩ ⟨k + 1, G'⟩

/-- Every official stabilization is a stabilization next to an `X` followed by commutations and
cyclic permutations. -/
theorem eqvGen_moveX_of_isStabilization {k : ℕ} {G : Grid.Diagram k} {G' : Grid.Diagram (k + 1)}
    (h : G.IsStabilization G') : Relation.EqvGen MoveX ⟨k, G⟩ ⟨k + 1, G'⟩ := by
  obtain ⟨G'', h1, h2⟩ := h.exists_isStabilizationX
  refine .trans _ _ _ (.rel _ _ (.stabilization h1)) ?_
  clear h h1
  induction h2 with
  | refl => exact .refl _
  | tail _ h ih =>
    exact .trans _ _ _ ih (.rel _ _ (h.elim (fun h => .commutation (Or.inl h)) .cyclicPermutation))

/-- The official grid moves connect the same grid diagrams, of any two grid numbers, as the official
cyclic permutations and commutations together with the stabilizations next to an `X`. -/
theorem eqvGen_move_iff {D D' : (k : ℕ) × Grid.Diagram k} :
    Relation.EqvGen (fun A B => Grid.Diagram.Move A.2 B.2) D D' ↔ Relation.EqvGen MoveX D D' := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'
    | rel A B h =>
      obtain ⟨k, G⟩ := A
      obtain ⟨l, G'⟩ := B
      cases h with
      | cyclicPermutation h => exact .rel _ _ (.cyclicPermutation h)
      | commutation h => exact .rel _ _ (.commutation h)
      | stabilization h => exact eqvGen_moveX_of_isStabilization h
      | destabilization h => exact .symm _ _ (eqvGen_moveX_of_isStabilization h)
  · refine fun h => h.mono ?_
    rintro _ _ (h | h | h)
    · exact .cyclicPermutation h
    · exact .commutation h
    · exact .stabilization h.isStabilization

end Published2.Links.GridMoves
