/-
The grid moves of the sources in their smallest form.
-/
import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Published3.Grid.ElementaryMoves

/-!
# Grid moves one step at a time

A cyclic permutation may be done one outer row or column at a time, and the new column of a
stabilization may be asked to stand next to the column of one of the two decorations of the row
that is split.  These smaller moves join the same grid diagrams as the grid moves.

## Main definitions and results

* `Grid.Diagram.OneStepMove`: the smaller moves.
* `Grid.Diagram.reflTransGen_oneStepMove_iff`: they join the same diagrams as the grid moves.
-/

namespace Grid.Diagram

open Equiv Relation Published3.Grid

variable {n : ℕ}

/-- The grid diagram `G'` arises from `G` by a stabilization whose new column stands immediately to
the left or to the right of the column of the `O` or of the `X` of the row that is split. -/
def IsNearStabilization (G : Diagram n) (G' : Diagram n.succ) : Prop :=
  ∃ (j : Fin n) (p rO rX : Fin n.succ),
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      (∃ c : Fin n, (G.O c = j ∨ G.X c = j) ∧
        ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)) ∧
      (∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)) ∧
      (∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)) ∧
      G'.O p = rX ∧ G'.X p = rO

/-- One small grid move between diagrams of any grid numbers: an outer row or column is moved to
the opposite side, two adjacent columns or rows commute, or a row is split with the new column next
to one of its decorations, or this is undone. -/
inductive OneStepMove : (k : ℕ) × Diagram k → (k : ℕ) × Diagram k → Prop
  | shift {n : ℕ} {G G' : Diagram n} (h : IsElementaryShift G G') : OneStepMove ⟨n, G⟩ ⟨n, G'⟩
  | commutation {n : ℕ} {G G' : Diagram n} (h : G.IsCommutation G') : OneStepMove ⟨n, G⟩ ⟨n, G'⟩
  | stabilization {n : ℕ} {G : Diagram n} {G' : Diagram n.succ} (h : G.IsNearStabilization G') :
      OneStepMove ⟨n, G⟩ ⟨n.succ, G'⟩
  | destabilization {n : ℕ} {G : Diagram n} {G' : Diagram n.succ} (h : G.IsNearStabilization G') :
      OneStepMove ⟨n.succ, G'⟩ ⟨n, G⟩

/-! ### The small moves can be undone -/

/-- Two pairs of places on a circle do not interleave, whichever pair cuts it. -/
private theorem onOneArc_symm {a b c d : Fin n} (hcd : c ≠ d) (h : OnOneArc a b c d) :
    OnOneArc c d a b := by
  simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  omega

/-- A small grid move can be undone by a small grid move. -/
theorem OneStepMove.symm {D D' : (k : ℕ) × Diagram k} (h : OneStepMove D D') :
    OneStepMove D' D := by
  cases h with
  | stabilization h => exact .destabilization h
  | destabilization h => exact .stabilization h
  | shift h =>
    obtain ⟨τ, hτ, h⟩ := h
    refine .shift ⟨τ.symm, hτ.symm.imp (fun h => by rw [h, symm_symm]) fun h => by rw [h], ?_⟩
    exact h.imp
      (fun h => ⟨by rw [h.1]; ext; simp, by rw [h.2]; ext; simp⟩)
      fun h => ⟨by rw [h.1]; ext; simp, by rw [h.2]; ext; simp⟩
  | @commutation n G G' h =>
    refine .commutation ?_
    obtain ⟨i, j, hij, hji, harc, hO, hX⟩ | ⟨i, j, hij, hji, harc, hO, hX⟩ := h
    · exact .inl ⟨i, j, hij, hji, by simpa [hO, hX] using onOneArc_symm (G.O_ne_X j) harc,
        by rw [hO]; ext; simp, by rw [hX]; ext; simp⟩
    · have hs (σ : Perm (Fin n)) (k : Fin n) : (swap i j * σ).symm k = σ.symm (swap i j k) := by
        rw [symm_apply_eq]; simp
      have hne : G.O.symm j ≠ G.X.symm j := fun h =>
        G.O_ne_X (G.O.symm j) (by rw [apply_symm_apply, h, apply_symm_apply])
      exact .inr ⟨i, j, hij, hji, by simpa [hO, hX, hs] using onOneArc_symm hne harc,
        by rw [hO]; ext; simp, by rw [hX]; ext; simp⟩

/-! ### Grid moves as sequences of small moves -/

/-- A diagram with its rows and its columns permuted. -/
private def permute (σ τ : Perm (Fin n)) (G : Diagram n) : Diagram n where
  O := σ * G.O * τ
  X := σ * G.X * τ
  O_ne_X _ h := G.O_ne_X _ (σ.injective h)

/-- Moving outer rows and columns one after the other shifts all rows and columns. -/
private theorem reflTransGen_permute (G : Diagram n) (a b : ℕ) :
    ReflTransGen OneStepMove ⟨n, G⟩ ⟨n, permute (finRotate n ^ a) (finRotate n ^ b) G⟩ := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ReflTransGen.refl
    | succ b ih =>
      exact ih.tail (.shift ⟨_, .inl rfl, .inl ⟨by simp [permute, pow_succ, mul_assoc],
        by simp [permute, pow_succ, mul_assoc]⟩⟩)
  | succ a ih =>
    exact ih.tail (.shift ⟨_, .inl rfl, .inr ⟨by simp [permute, pow_succ', mul_assoc],
      by simp [permute, pow_succ', mul_assoc]⟩⟩)

/-- A cyclic permutation is a sequence of small grid moves. -/
theorem IsCyclicPermutation.reflTransGen_oneStepMove {G G' : Diagram n}
    (h : G.IsCyclicPermutation G') : ReflTransGen OneStepMove ⟨n, G⟩ ⟨n, G'⟩ := by
  obtain ⟨a, b, hO, hX⟩ := h
  have hcycle (a : Fin n) : finRotate n ^ (a : ℕ) = finCycle a := by
    ext i
    rw [finCycle_eq_finRotate_iterate, Perm.coe_pow]
  have : G' = permute (finRotate n ^ (a : ℕ)) (finRotate n ^ (b : ℕ)) G := by
    rw [hcycle, hcycle]
    cases G'
    simp_all [permute]
  exact this ▸ reflTransGen_permute G a b

/-- A stabilization is a sequence of small grid moves. -/
theorem IsStabilization.reflTransGen_oneStepMove {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') : ReflTransGen OneStepMove ⟨n, G⟩ ⟨n.succ, G'⟩ := by
  obtain ⟨G'', ⟨j, p, rO, rX, hr, ⟨c, hc, hp⟩, hG⟩, hchain⟩ := h.exists_isStabilizationX
  refine .head (b := ⟨n.succ, G''⟩)
    (.stabilization ⟨j, p, rO, rX, hr, ⟨c, Or.inr hc, hp⟩, hG⟩) ?_
  clear h hG
  induction hchain with
  | refl => exact .refl
  | tail _ h ih =>
    exact h.elim (fun h => ih.tail (.commutation (Or.inl h)))
      fun h => ih.trans h.reflTransGen_oneStepMove

/-- Moving one outer row or column is a cyclic permutation, except that the empty diagram has
none. -/
private theorem reflTransGen_move_of_isElementaryShift {G G' : Diagram n}
    (h : IsElementaryShift G G') :
    ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ ⟨n, G'⟩ := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain _ | n := n
  · have : G = G' := by
      cases G; cases G'
      congr 1 <;> exact Subsingleton.elim _ _
    exact this ▸ .refl
  · obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), τ = finCycle a :=
      hτ.elim (fun h => ⟨1, h.trans (by ext; simp)⟩)
        fun h => ⟨-1, h.trans (by ext i; rw [(symm_apply_eq _).2]; simp)⟩
    have h0 : (finCycle 0 : Perm (Fin (n + 1))) = 1 := by ext; simp
    exact .single (.cyclicPermutation (h.elim
      (fun h => ⟨0, a, by rw [h.1, h0, ha, one_mul], by rw [h.2, h0, ha, one_mul]⟩)
      fun h => ⟨a, 0, by rw [h.1, h0, ha, mul_one], by rw [h.2, h0, ha, mul_one]⟩))

/-- **The small grid moves suffice.**  Two grid diagrams, of any grid numbers, are joined by a
finite sequence of grid moves exactly when they are joined by a finite sequence of small ones. -/
theorem reflTransGen_oneStepMove_iff {D D' : (k : ℕ) × Diagram k} :
    ReflTransGen OneStepMove D D' ↔
      ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) D D' := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      refine ih.trans ?_
      clear ih
      cases h with
      | shift h => exact reflTransGen_move_of_isElementaryShift h
      | commutation h => exact .single (.commutation h)
      | stabilization h =>
        obtain ⟨j, p, rO, rX, hr, -, h⟩ := h
        exact .single (.stabilization ⟨j, p, rO, rX, hr, h⟩)
      | destabilization h =>
        obtain ⟨j, p, rO, rX, hr, -, h⟩ := h
        exact .single (.destabilization ⟨j, p, rO, rX, hr, h⟩)
  · intro h
    induction h with
    | refl => exact .refl
    | @tail A B _ h ih =>
      refine ih.trans ?_
      clear ih
      obtain ⟨k, G⟩ := A
      obtain ⟨l, G'⟩ := B
      cases h with
      | cyclicPermutation h => exact h.reflTransGen_oneStepMove
      | commutation h => exact .single (.commutation h)
      | stabilization h => exact h.reflTransGen_oneStepMove
      | destabilization h =>
        exact ReflTransGen.mono (fun _ _ h => OneStepMove.symm h) _ _
          h.reflTransGen_oneStepMove.swap

end Grid.Diagram
