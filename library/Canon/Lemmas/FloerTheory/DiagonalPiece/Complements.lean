/-
The complements of the curves of the reflected and capped code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Circuits

/-!
# The complements in the reflected and capped code

The complement of the α-curves of the new code consists of that of the old β-circles and of the
inner cells, which reach the base point across rows; in the same way the complement of the new
β-circles reaches it across columns.  So connected complements stay connected.

## Main statements

* `FloerTheory.DiagonalPiece.alpha_complement`, `FloerTheory.DiagonalPiece.beta_complement`: the
  two complements.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer Function

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2}

/-- The inner cell on the side of rank less. -/
def IsBelow (rank : Fin 6 → ℕ) (r : Fin 6) (x : ZMod 4 ⊕ Fin 6) : Prop :=
  Sum.elim (fun _ => True) (fun r' => rank r' < rank r) x

instance (rank : Fin 6 → ℕ) (r : Fin 6) (x : ZMod 4 ⊕ Fin 6) : Decidable (IsBelow rank r x) := by
  unfold IsBelow
  rcases x with _ | _ <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- Across rows every inner cell leads down to the diagonal. -/
theorem exists_down : ∀ r : Fin 6, ∃ s : Path × ZMod 4, (s.2 = 1 ∨ s.2 = 3) ∧
    (cellClass (cornerCell s.1 s.2) = Sum.inr r ∧
        IsBelow (fun r' => 5 - r'.val) r (cellClass (cornerCell s.1 (s.2 - 1))) ∨
      cellClass (cornerCell s.1 (s.2 - 1)) = Sum.inr r ∧
        IsBelow (fun r' => 5 - r'.val) r (cellClass (cornerCell s.1 s.2))) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- Across columns every inner cell leads left to the diagonal. -/
theorem exists_left : ∀ r : Fin 6, ∃ s : Path × ZMod 4, (s.2 = 0 ∨ s.2 = 2) ∧
    (cellClass (cornerCell s.1 s.2) = Sum.inr r ∧
        IsBelow (fun r' => r'.val) r (cellClass (cornerCell s.1 (s.2 - 1))) ∨
      cellClass (cornerCell s.1 (s.2 - 1)) = Sum.inr r ∧
        IsBelow (fun r' => r'.val) r (cellClass (cornerCell s.1 s.2))) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- **A property of corners that holds at all reflected corners and crosses the arcs of one kind
in the piece holds everywhere.** -/
theorem forall_of_descent (h : ∀ d, edge₀ (edge₀ d) = d) {R : Fin (m + 8) × ZMod 4 → Prop}
    (hface : ∀ d, R (faceNext (edge p₀ edge₀) d) ↔ R d) (hold : ∀ c, R (reflectCorner p₀ c))
    {J : ZMod 4 → Prop}
    (hcross : ∀ (q : Path) j, J j → (R (edge p₀ edge₀ (newPoint q, j)) ↔ R (newPoint q, j)))
    {rank : Fin 6 → ℕ}
    (hmove : ∀ r : Fin 6, ∃ s : Path × ZMod 4, J s.2 ∧
      (cellClass (cornerCell s.1 s.2) = Sum.inr r ∧
          IsBelow rank r (cellClass (cornerCell s.1 (s.2 - 1))) ∨
        cellClass (cornerCell s.1 (s.2 - 1)) = Sum.inr r ∧
          IsBelow rank r (cellClass (cornerCell s.1 s.2))))
    (d : Fin (m + 8) × ZMod 4) : R d := by
  have hrep : ∀ x, R x ↔ R (labelCorner p₀ (circuitLabel p₀ x)) := fun x => by
    obtain ⟨k, hk⟩ := exists_iterate_label (p₀ := p₀) (edge₀ := edge₀) x
    conv_lhs => rw [← hk]
    generalize labelCorner p₀ (circuitLabel p₀ x) = y
    clear hk
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, ih, hface]
  have hpiece : ∀ (q : Path) (j : ZMod 4), R (newPoint q, j) ↔
      R (labelCorner p₀ (Sum.map (Prod.mk p₀) id (cellClass (cornerCell q j)))) := fun q j => by
    rw [hrep, show circuitLabel p₀ (newPoint q, j) = _ from
      circuitLabel_placeCorner (Sum.inr (q, j))]
    rfl
  have hinner : ∀ r, R (labelCorner p₀ (Sum.inr r)) := fun r => by
    induction hn : rank r using Nat.strong_induction_on generalizing r with
    | _ n ih =>
      obtain ⟨s, hs, hdis⟩ := hmove r
      have hbelow : ∀ x, IsBelow rank r x →
          R (labelCorner p₀ (Sum.map (Prod.mk p₀) id x)) := fun x hx => by
        rcases x with i | r'
        · exact hold _
        · exact ih _ (hn ▸ hx) r' rfl
      have hacr : R (newPoint s.1, s.2 - 1) ↔ R (newPoint s.1, s.2) := by
        rw [← hcross s.1 s.2 hs, ← hface (edge p₀ edge₀ _), faceNext, edge_edge h]
      rw [hpiece, hpiece] at hacr
      rcases hdis with ⟨e, hb⟩ | ⟨e, hb⟩
      · simpa [e] using hacr.1 (hbelow _ hb)
      · simpa [e] using hacr.2 (hbelow _ hb)
  rw [hrep]
  rcases circuitLabel p₀ d with c | r
  exacts [hold c, hinner r]

/-- A crossing of a reflected arc on the old code. -/
theorem iff_reflectCorner_edge (h : ∀ d, edge₀ (edge₀ d) = d)
    {R : Fin (m + 8) × ZMod 4 → Prop} (hface : ∀ d, R (faceNext (edge p₀ edge₀) d) ↔ R d)
    (t : Fin m × ZMod 4)
    (hR : R (edge p₀ edge₀ (reflectEnd p₀ t)) ↔ R (reflectEnd p₀ t)) :
    R (reflectCorner p₀ (edge₀ t)) ↔ R (reflectCorner p₀ t) := by
  have key : ∀ u, R (reflectEnd p₀ u) ↔ R (reflectCorner p₀ (edge₀ u)) := fun u => by
    rw [← hface (reflectEnd p₀ u), faceNext_reflectEnd]
  rw [edge_reflectEnd, key, key, h] at hR
  exact hR.symm

/-- **The complement of the new α-curves is connected when that of the old β-circles is.** -/
theorem alpha_complement (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hold : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P₀, R d) →
      (∀ d, R (faceNext edge₀ d) ↔ R d) → (∀ d, IsAlphaEnd p₀ d → (R (edge₀ d) ↔ R d)) → ∀ d, R d)
    (R : Fin (m + 8) × ZMod 4 → Prop) (hP : ∀ d ∈ marked p₀ P₀, R d)
    (hface : ∀ d, R (faceNext (edge p₀ edge₀) d) ↔ R d)
    (hcross : ∀ d, ¬IsAlphaEnd (oldPoint p₀) d → (R (edge p₀ edge₀ d) ↔ R d)) :
    ∀ d, R d := by
  refine forall_of_descent h.edge_edge hface ?_ (J := fun j => j = 1 ∨ j = 3)
    (fun q j hj => hcross _ ?_) exists_down
  · exact hold (fun c => R (reflectCorner p₀ c))
      (fun c hc => hP _ ((mem_marked_reflectCorner h.base_mem c).2 hc))
      (iff_reflectCorner_faceNext h.edge_edge hface)
      fun t ht => iff_reflectCorner_edge h.edge_edge hface t
        (hcross _ fun e => (isAlphaEnd_reflectEnd t).1 e ht)
  · rcases hj with rfl | rfl <;>
      simp +decide [IsAlphaEnd, (oldPoint_ne_newPoint _ _).symm]

/-- **The complement of the new β-circles is connected when that of the old α-curves is.** -/
theorem beta_complement (h : IsLoopCode p₀ edge₀ low₀ P₀)
    (hold : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P₀, R d) →
      (∀ d, R (faceNext edge₀ d) ↔ R d) → (∀ d, ¬IsAlphaEnd p₀ d → (R (edge₀ d) ↔ R d)) →
        ∀ d, R d)
    (R : Fin (m + 8) × ZMod 4 → Prop) (hP : ∀ d ∈ marked p₀ P₀, R d)
    (hface : ∀ d, R (faceNext (edge p₀ edge₀) d) ↔ R d)
    (hcross : ∀ d, IsAlphaEnd (oldPoint p₀) d → (R (edge p₀ edge₀ d) ↔ R d)) :
    ∀ d, R d := by
  refine forall_of_descent h.edge_edge hface ?_ (J := fun j => j = 0 ∨ j = 2)
    (fun q j hj => hcross _ (Or.inr hj)) exists_left
  exact hold (fun c => R (reflectCorner p₀ c))
    (fun c hc => hP _ ((mem_marked_reflectCorner h.base_mem c).2 hc))
    (iff_reflectCorner_faceNext h.edge_edge hface)
    fun t ht => iff_reflectCorner_edge h.edge_edge hface t
      (hcross _ ((isAlphaEnd_reflectEnd t).2 ht))

end FloerTheory.DiagonalPiece
