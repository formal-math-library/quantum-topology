import Canon.Lemmas.Links2.Proofs.Grid.Moves
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Splitting

/-!
# Grid diagrams and grid moves in the proof of Cromwell's theorem

The proof of Cromwell's theorem has its own grid diagrams `Canon.GridDiagram`, of positive grid
number, and its own moves: cyclic permutations by one line, commutations of lines that follow one
another cyclically, and stabilizations whose new column touches a marking of the split row.  The
official notions are `Grid.Diagram` and `Grid.Diagram.Move`.

## Main results

* `diagramEquiv`: the grid diagrams of the proof are the official ones of positive grid number.
* `isCyclicPermutation_iff`: the cyclic permutations agree.
* `isStabilization_iff`: the stabilizations of the proof are the official ones in which the new
  column touches the column of a marking of the split row.
* `reflTransGen_gridMove_iff`: the two kinds of moves connect the same grid diagrams.
* `exists_move_not_gridMove`, `exists_gridMove_not_move`: single moves differ; a cyclic permutation
  by two lines takes two moves of the proof, and a commutation of the last and the first column
  takes several official moves.
-/

open Equiv

namespace Published2.Links.GridCromwell

variable {n m : ℕ}

/-- The official grid diagram with the same markings. -/
def toDiagram (G : Canon.GridDiagram n) : Grid.Diagram n where
  O := G.O
  X := G.X
  O_ne_X := G.O_ne_X

/-- The grid diagrams of the proof are the official grid diagrams of positive grid number. -/
def diagramEquiv (n : ℕ) : Canon.GridDiagram n ≃ {_G : Grid.Diagram n // 0 < n} where
  toFun G := ⟨toDiagram G, G.pos⟩
  invFun G := ⟨G.1.O, G.1.X, G.1.O_ne_X, G.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Cyclic permutations** of the proof are the official ones, for all pairs of grid diagrams of
positive grid number. -/
theorem isCyclicPermutation_iff {G G' : Canon.GridDiagram n} :
    G.IsCyclicPermutation G' ↔ (toDiagram G).IsCyclicPermutation (toDiagram G') := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨b, a, Equiv.ext fun i => (h i).1, Equiv.ext fun i => (h i).2⟩
  · rintro ⟨b, a, hO, hX⟩
    exact ⟨a, b, fun i => ⟨Equiv.congr_fun hO i, Equiv.congr_fun hX i⟩⟩

/-- Of two neighbouring rows `p` and `q` that replace the row `j`, the numbering of the rows that
leaves out `p` sends the row `j` to `q` and the other rows to their new numbers. -/
theorem succAbove_eq_splitRow {j : Fin n} {p q : Fin (n + 1)}
    (h : (p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc)) (r : Fin n) :
    p.succAbove r = Grid.Diagram.splitRow j q r := by
  rw [Grid.Diagram.splitRow]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases lt_trichotomy r j with hr | rfl | hr
  · rw [if_neg hr.ne, if_pos hr, Fin.succAbove_castSucc_of_lt _ _ hr]
  · rw [if_pos rfl, Fin.succAbove_castSucc_self]
  · rw [if_neg hr.ne', if_neg hr.not_gt, Fin.succAbove_castSucc_of_le _ _ hr.le]
  · rw [if_neg hr.ne, if_pos hr, Fin.succAbove_succ_of_le _ _ hr.le]
  · rw [if_pos rfl, Fin.succAbove_succ_self]
  · rw [if_neg hr.ne', if_neg hr.not_gt, Fin.succAbove_succ_of_lt _ _ hr]

/-- Splitting the row `j` and inserting the column `c` is an official stabilization with the same
row and column, in which the `O` of the row `j` goes to the row `q` and its `X` to the row `p`. -/
theorem isSplitting_iff {G : Canon.GridDiagram n} {H : Canon.GridDiagram (n + 1)} {j : Fin n}
    {c p q : Fin (n + 1)} :
    G.IsSplitting H j c p q ↔
      ((q = j.castSucc ∧ p = j.succ) ∨ (q = j.succ ∧ p = j.castSucc)) ∧
        (∀ i, H.O (c.succAbove i) = Grid.Diagram.splitRow j q (G.O i)) ∧
        (∀ i, H.X (c.succAbove i) = Grid.Diagram.splitRow j p (G.X i)) ∧ H.O c = p ∧ H.X c = q := by
  have hpq : (p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc) ↔
      (q = j.castSucc ∧ p = j.succ) ∨ (q = j.succ ∧ p = j.castSucc) := by tauto
  constructor
  · rintro ⟨h, hO, hX, hs⟩
    exact ⟨hpq.1 h, fun i => (hs i).1.trans (succAbove_eq_splitRow h _),
      fun i => (hs i).2.trans (succAbove_eq_splitRow (hpq.1 h) _), hO, hX⟩
  · rintro ⟨h, hsO, hsX, hO, hX⟩
    exact ⟨hpq.2 h, hO, hX, fun i => ⟨(hsO i).trans (succAbove_eq_splitRow (hpq.2 h) _).symm,
      (hsX i).trans (succAbove_eq_splitRow h _).symm⟩⟩

/-- **Stabilizations** of the proof are the official ones in which the new column touches the column
of a marking of the split row, for all pairs of grid diagrams of grid numbers `n > 0` and
`n + 1`. -/
theorem isStabilization_iff {G : Canon.GridDiagram n} {H : Canon.GridDiagram (n + 1)} :
    G.IsStabilization H ↔
      ∃ (j : Fin n) (c rO rX : Fin (n + 1)),
        (((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
          (∀ i, (toDiagram H).O (c.succAbove i) =
            Grid.Diagram.splitRow j rO ((toDiagram G).O i)) ∧
          (∀ i, (toDiagram H).X (c.succAbove i) =
            Grid.Diagram.splitRow j rX ((toDiagram G).X i)) ∧
          (toDiagram H).O c = rX ∧ (toDiagram H).X c = rO) ∧
        ∃ i, ((toDiagram G).O i = j ∨ (toDiagram G).X i = j) ∧ (c = i.castSucc ∨ c = i.succ) := by
  constructor
  · rintro ⟨j, i, hi, c, hc, p, q, h⟩
    exact ⟨j, c, q, p, isSplitting_iff.1 h, i, hi, hc⟩
  · rintro ⟨j, c, q, p, h, i, hi, hc⟩
    exact ⟨j, i, hi, c, hc, p, q, isSplitting_iff.2 h⟩

/-- A stabilization of the proof is an official stabilization. -/
theorem isStabilization_toDiagram {G : Canon.GridDiagram n} {H : Canon.GridDiagram (n + 1)}
    (h : G.IsStabilization H) : (toDiagram G).IsStabilization (toDiagram H) :=
  let ⟨j, c, q, p, h, _⟩ := isStabilization_iff.1 h
  ⟨j, c, q, p, h⟩

/-- Every official stabilization is a sequence of moves of the proof. -/
theorem moveReachable_of_isStabilization {G : Canon.GridDiagram n} {H : Canon.GridDiagram (n + 1)}
    (h : (toDiagram G).IsStabilization (toDiagram H)) : G.MoveReachable H :=
  let ⟨_, _, _, _, h⟩ := h
  (isSplitting_iff.2 h).moveReachable

/-! ### Commutations -/

/-- The cyclic order of the rows is described in the same way. -/
theorem nonInterleaved_iff {a b c d : Fin n} :
    Canon.GridDiagram.NonInterleaved a b c d ↔ Grid.Diagram.OnOneArc a b c d := by
  simp only [Canon.GridDiagram.NonInterleaved, Canon.GridDiagram.inOpenArc_iff_order,
    Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def]

/-- One official commutation or cyclic permutation. -/
def Step (A B : Grid.Diagram n) : Prop := A.IsCommutation B ∨ A.IsCyclicPermutation B

/-- Steps are invariant under the reflection in the diagonal. -/
theorem Step.flip {A B : Grid.Diagram n} (h : Step A B) :
    Step (GridMoves.flip A) (GridMoves.flip B) := by
  refine h.imp (fun h => ?_) fun ⟨a, b, hO, hX⟩ => ?_
  · rw [GridMoves.isCommutation_iff_isColumnCommutation] at h ⊢
    exact h.symm
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := a.isLt; omega⟩
    have hc : ∀ c : Fin (n + 1), (finCycle c)⁻¹ = finCycle (-c) := fun c =>
      Equiv.ext fun i => sub_eq_add_neg i c
    have key : ∀ σ τ : Perm (Fin (n + 1)), τ = finCycle a * σ * finCycle b →
        τ⁻¹ = finCycle (-b) * σ⁻¹ * finCycle (-a) := by
      rintro σ τ rfl
      rw [mul_inv_rev, mul_inv_rev, hc, hc, mul_assoc]
    exact ⟨-b, -a, key _ _ hO, key _ _ hX⟩

/-- An exchange of two columns that follow one another cyclically is a sequence of official
commutations and cyclic permutations. -/
theorem reflTransGen_step_of_isColumnCommutation {G G' : Canon.GridDiagram n}
    (h : G.IsColumnCommutation G') :
    Relation.ReflTransGen Step (toDiagram G) (toDiagram G') := by
  obtain ⟨i, j, hij, harc, hO, hX⟩ := h
  rw [nonInterleaved_iff] at harc
  rw [Canon.val_sub_eq] at hij
  split_ifs at hij with hle
  · have hlt : i < j := lt_of_le_of_ne hle (by rintro rfl; omega)
    exact .single (.inl (.inl ⟨i, j, hlt, by omega, harc, hO, hX⟩))
  · -- the last column and the first one: shift the columns, exchange, shift back
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    have hi := i.isLt
    have hj : (j : ℕ) = 0 := by omega
    have hi' : (i : ℕ) = n := by omega
    have hn : n ≠ 0 := fun h => hle (Fin.le_def.2 (by omega))
    let shift (H : Canon.GridDiagram (n + 1)) : Grid.Diagram (n + 1) :=
      ⟨H.O * finCycle 1, H.X * finCycle 1, fun k => H.O_ne_X _⟩
    have h0 : finCycle (0 : Fin (n + 1)) = 1 := Equiv.ext fun k => add_zero k
    have hshift : ∀ H, (toDiagram H).IsCyclicPermutation (shift H) := fun H =>
      ⟨0, 1, by rw [h0, one_mul]; rfl, by rw [h0, one_mul]; rfl⟩
    have hback : ∀ H, (shift H).IsCyclicPermutation (toDiagram H) := fun H =>
      ⟨0, -1, Equiv.ext fun k => by simp [shift, toDiagram, h0],
        Equiv.ext fun k => by simp [shift, toDiagram, h0]⟩
    have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hi1 : ((i - 1 : Fin (n + 1)) : ℕ) = n - 1 := by
      rw [Canon.val_sub_eq, if_pos (Fin.le_def.2 (by omega)), hi', h1]
    have hj1 : ((j - 1 : Fin (n + 1)) : ℕ) = n := by
      rw [Canon.val_sub_eq, if_neg (fun h => by rw [Fin.le_def] at h; omega), hj, h1]
      omega
    have hswap : swap i j * finCycle 1 = finCycle 1 * swap (i - 1) (j - 1) :=
      swap_mul_eq_mul_swap (finCycle 1) i j
    refine .tail (.tail (.single (.inr (hshift G))) (.inl (.inl
      ⟨i - 1, j - 1, Fin.lt_def.2 (by omega), by omega, ?_, ?_, ?_⟩))) (.inr (hback G'))
    · simpa [shift] using harc
    · change G'.O * _ = G.O * _ * _
      rw [hO, mul_assoc, hswap, mul_assoc]
    · change G'.X * _ = G.X * _ * _
      rw [hX, mul_assoc, hswap, mul_assoc]

/-- A commutation of the proof is a sequence of official commutations and cyclic permutations. -/
theorem reflTransGen_step_of_isCommutation {G G' : Canon.GridDiagram n}
    (h : G.IsCommutation G') : Relation.ReflTransGen Step (toDiagram G) (toDiagram G') :=
  h.elim reflTransGen_step_of_isColumnCommutation fun h =>
    (reflTransGen_step_of_isColumnCommutation h).lift GridMoves.flip fun _ _ => Step.flip

/-- An official commutation is a commutation of the proof. -/
theorem isCommutation_of_toDiagram {G G' : Canon.GridDiagram n}
    (h : (toDiagram G).IsCommutation (toDiagram G')) : G.IsCommutation G' := by
  have key : ∀ {A B : Canon.GridDiagram n}, (toDiagram A).IsColumnCommutation (toDiagram B) →
      A.IsColumnCommutation B := by
    rintro A B ⟨i, j, hij, hle, harc, hO, hX⟩
    refine ⟨i, j, ?_, nonInterleaved_iff.2 harc, hO, hX⟩
    rw [Canon.val_sub_eq, if_pos hij.le]
    rw [Fin.lt_def] at hij
    omega
  rw [GridMoves.isCommutation_iff_isColumnCommutation] at h
  exact h.imp key fun h => key (A := G.transpose) (B := G'.transpose) h

/-! ### Sequences of moves -/

/-- Every official cyclic permutation is a sequence of cyclic permutations by one line. -/
theorem moveReachable_of_isCyclicPermutation {G G' : Canon.GridDiagram n}
    (h : (toDiagram G).IsCyclicPermutation (toDiagram G')) : G.MoveReachable G' := by
  have hc : ∀ c : Fin n, finCycle c = finRotate n ^ (c : ℕ) := fun c =>
    Equiv.ext fun i => by
      rw [finCycle_eq_finRotate_iterate, ← Perm.coe_pow]
  have hpos : ∀ {A B : Canon.GridDiagram n}, A.O = B.O → A.X = B.X → A = B := by
    rintro ⟨O, X, _, _⟩ ⟨O', X', _, _⟩ (rfl : O = O') (rfl : X = X')
    rfl
  have key : ∀ (a b : ℕ) (H : Canon.GridDiagram n), H.O = finRotate n ^ a * G.O * finRotate n ^ b →
      H.X = finRotate n ^ a * G.X * finRotate n ^ b → G.MoveReachable H := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro H hO hX
        obtain rfl : H = G := hpos (by simpa using hO) (by simpa using hX)
        exact .refl
      | succ b ih =>
        intro H hO hX
        refine (ih ⟨H.O * (finRotate n)⁻¹, H.X * (finRotate n)⁻¹, fun i => H.O_ne_X _, H.pos⟩ ?_
          ?_).tail (.cyclicPermutation (.inr (.inr (.inl ⟨?_, ?_⟩))))
        · change H.O * _ = _
          rw [hO, pow_succ, ← mul_assoc, mul_inv_cancel_right]
        · change H.X * _ = _
          rw [hX, pow_succ, ← mul_assoc, mul_inv_cancel_right]
        · exact (inv_mul_cancel_right _ _).symm
        · exact (inv_mul_cancel_right _ _).symm
    | succ a ih =>
      intro b H hO hX
      refine (ih b ⟨(finRotate n)⁻¹ * H.O, (finRotate n)⁻¹ * H.X,
        fun i h => H.O_ne_X i ((finRotate n)⁻¹.injective h), H.pos⟩ ?_ ?_).tail
          (.cyclicPermutation (.inl ⟨?_, ?_⟩))
      · change _ * H.O = _
        rw [hO, pow_succ', mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc]
      · change _ * H.X = _
        rw [hX, pow_succ', mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc]
      · exact (mul_inv_cancel_left _ _).symm
      · exact (mul_inv_cancel_left _ _).symm
  obtain ⟨a, b, hO, hX⟩ := h
  rw [hc, hc] at hO hX
  exact key a b G' hO hX

/-- A move of the proof is a sequence of official moves. -/
theorem reflTransGen_move_of_gridMove {D D' : (k : ℕ) × Canon.GridDiagram k}
    (h : Canon.GridMove D D') :
    Relation.ReflTransGen (fun A B : (k : ℕ) × Grid.Diagram k => Grid.Diagram.Move A.2 B.2)
      ⟨D.1, toDiagram D.2⟩ ⟨D'.1, toDiagram D'.2⟩ := by
  cases h with
  | cyclicPermutation h =>
    exact .single (.cyclicPermutation (isCyclicPermutation_iff.1 h.isCyclicPermutation))
  | commutation h =>
    exact (reflTransGen_step_of_isCommutation h).lift (fun A => (⟨_, A⟩ : (k : ℕ) × Grid.Diagram k))
      fun A B h => h.elim .commutation .cyclicPermutation
  | stabilization h => exact .single (.stabilization (isStabilization_toDiagram h))
  | destabilization h => exact .single (.destabilization (isStabilization_toDiagram h))

/-- An official move of a diagram of positive grid number leads to one of positive grid number and
is a sequence of moves of the proof. -/
theorem exists_moveReachable_of_move {G : Canon.GridDiagram n} {D : Grid.Diagram m}
    (h : (toDiagram G).Move D) :
    ∃ H : Canon.GridDiagram m, toDiagram H = D ∧ G.MoveReachable H := by
  have hpos := G.pos
  generalize hG : toDiagram G = A at h
  cases h with
  | @cyclicPermutation _ _ D h =>
    refine ⟨⟨D.O, D.X, D.O_ne_X, hpos⟩, rfl, moveReachable_of_isCyclicPermutation ?_⟩
    rw [hG]
    exact h
  | @commutation _ _ D h =>
    refine ⟨⟨D.O, D.X, D.O_ne_X, hpos⟩, rfl, .single (.commutation (isCommutation_of_toDiagram ?_))⟩
    rw [hG]
    exact h
  | @stabilization _ _ D h =>
    refine ⟨⟨D.O, D.X, D.O_ne_X, Nat.succ_pos _⟩, rfl, moveReachable_of_isStabilization ?_⟩
    rw [hG]
    exact h
  | @destabilization _ D _ h =>
    have hm : 0 < m := h.choose.pos
    refine ⟨⟨D.O, D.X, D.O_ne_X, hm⟩, rfl,
      Canon.GridDiagram.moveReachable_symm (moveReachable_of_isStabilization ?_)⟩
    rw [hG]
    exact h

/-- **Grid moves.**  The moves of the proof and the official grid moves connect the same grid
diagrams of positive grid number. -/
theorem reflTransGen_gridMove_iff {G : Canon.GridDiagram n} {H : Canon.GridDiagram m} :
    Relation.ReflTransGen Canon.GridMove ⟨n, G⟩ ⟨m, H⟩ ↔
      Relation.ReflTransGen (fun A B : (k : ℕ) × Grid.Diagram k => Grid.Diagram.Move A.2 B.2)
        ⟨n, toDiagram G⟩ ⟨m, toDiagram H⟩ := by
  constructor
  · intro h
    exact h.lift' (fun D => (⟨D.1, toDiagram D.2⟩ : (k : ℕ) × Grid.Diagram k))
      fun _ _ => reflTransGen_move_of_gridMove
  · intro h
    suffices ∀ D, Relation.ReflTransGen
        (fun A B : (k : ℕ) × Grid.Diagram k => Grid.Diagram.Move A.2 B.2) ⟨n, toDiagram G⟩ D →
        ∃ K : Canon.GridDiagram D.1, toDiagram K = D.2 ∧ G.MoveReachable K by
      obtain ⟨K, hK, h⟩ := this _ h
      have hKH : K = H := (diagramEquiv m).injective (Subtype.ext hK)
      exact hKH ▸ h
    clear h
    intro D hD
    induction hD with
    | refl => exact ⟨G, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨K, hK, hGK⟩ := ih
      obtain ⟨K', hK', h'⟩ := exists_moveReachable_of_move (hK ▸ h)
      exact ⟨K', hK', hGK.trans h'⟩

/-! ### Single moves -/

/-- A move of the proof that keeps the grid number is a cyclic permutation by one line or a
commutation. -/
theorem gridMove_iff_of_eq {G G' : Canon.GridDiagram n} :
    Canon.GridMove ⟨n, G⟩ ⟨n, G'⟩ ↔ G.IsCyclicShift G' ∨ G.IsCommutation G' := by
  refine ⟨fun h => ?_, fun h => h.elim .cyclicPermutation .commutation⟩
  generalize hA : (⟨n, G⟩ : (k : ℕ) × Canon.GridDiagram k) = A at h
  generalize hB : (⟨n, G'⟩ : (k : ℕ) × Canon.GridDiagram k) = B at h
  cases h with
  | cyclicPermutation h => cases hA; cases hB; exact .inl h
  | commutation h => cases hA; cases hB; exact .inr h
  | stabilization h => cases hA; exact absurd (congrArg Sigma.fst hB) (by simp)
  | destabilization h => cases hB; exact absurd (congrArg Sigma.fst hA) (by simp)

/-- An official move that keeps the grid number is a cyclic permutation or a commutation. -/
theorem move_iff_of_eq {G G' : Grid.Diagram n} :
    G.Move G' ↔ G.IsCyclicPermutation G' ∨ G.IsCommutation G' := by
  refine ⟨fun h => ?_, fun h => h.elim .cyclicPermutation .commutation⟩
  cases h with
  | cyclicPermutation h => exact .inl h
  | commutation h => exact .inr h

/-- A cyclic permutation by two rows is one official move and no single move of the proof. -/
theorem exists_move_not_gridMove : ∃ G G' : Canon.GridDiagram 4,
    (toDiagram G).Move (toDiagram G') ∧ ¬ Canon.GridMove ⟨4, G⟩ ⟨4, G'⟩ := by
  refine ⟨⟨1, finRotate 4, by decide, by decide⟩,
    ⟨finRotate 4 ^ 2, finRotate 4 ^ 3, by decide, by decide⟩, ?_, ?_⟩
  · rw [move_iff_of_eq]
    decide
  · rw [gridMove_iff_of_eq]
    decide

/-- A commutation of the last and the first column is one move of the proof and no single official
move. -/
theorem exists_gridMove_not_move : ∃ G G' : Canon.GridDiagram 4,
    Canon.GridMove ⟨4, G⟩ ⟨4, G'⟩ ∧ ¬ (toDiagram G).Move (toDiagram G') := by
  let O : Perm (Fin 4) := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩
  let X : Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
  refine ⟨⟨O, X, by decide, by decide⟩, ⟨O * swap 3 0, X * swap 3 0, by decide, by decide⟩, ?_, ?_⟩
  · rw [gridMove_iff_of_eq]
    decide
  · rw [move_iff_of_eq]
    decide

end Published2.Links.GridCromwell
