import Canon.Lemmas.Diagram.Raw.Checkerboard
import Canon.Lemmas.LinkPoly.PeriodicBracket
import Canon.Published.LinkDiagram.PeriodicCover

/-!
# Periodic diagrams as cyclic coverings

`Published.LinkDiagram.PeriodicCover` is a diagram with a rotation of order `p` and the quotient
diagram, and `Diagram.PD.CyclicCover` is a cyclic covering of order `p` of diagrams. A periodic
diagram covers its quotient. A covering comes from a rotation if its connected pieces move as those
of a rotated diagram do. For a prime `p` they always do.

## Main results

* `Published.Links.PeriodicCover.equiv`: the periodic diagrams of period `p > 1` are the cyclic
  coverings that satisfy `Published.Links.PeriodicCover.IsRotation`.
* `Published.Links.PeriodicCover.equivOfPrime`: for a prime `p` they are the cyclic coverings.
-/

namespace Published.Links.PeriodicCover

open _root_.Diagram Published.LinkDiagram Function

variable {D Q : PD} {p : ℕ}

/-- The condition under which a cyclic covering comes from a rotation of the plane: a connected
piece that comes back to its place before a full turn is invariant. -/
def IsRotation (C : D.CyclicCover Q p) : Prop :=
  ∀ k d, ¬ p ∣ k → (C.deck^[k] d).1 ∈ D.ball d.1 D.numCrossings →
    (C.deck d).1 ∈ D.ball d.1 D.numCrossings

/-- The numbers of components without crossings satisfy the two formulas at the same time. -/
lemma loops_iff {a l m : ℕ} (hp : 0 < p) (h : a ≤ m) :
    l + (p - 1) * a = p * m ↔ l = a + p * (m - a) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.succ_sub_one, Nat.add_sub_cancel_left, Nat.succ_eq_add_one]
  constructor <;> intro h <;> linarith

/-- A periodic diagram covers its quotient cyclically. -/
def toCover (h : PeriodicCover p D Q) : D.CyclicCover Q p where
  deck := h.turn
  proj := h.proj
  deck_iterate_eq_iff := h.turn_pow_eq_iff
  deck_edge := h.turn_edge
  deck_rot := h.turn_rot
  proj_edge := h.proj_edge
  proj_rot := h.proj_rot
  proj_isOver := h.isOver_proj
  proj_surjective := h.proj_surjective
  proj_deck _ := ((h.proj_eq_iff _ _).2 ⟨1, rfl⟩).symm
  exists_iterate d e := (h.proj_eq_iff d e).1
  fixedLoops := h.around
  fixedLoops_le := h.around_le
  loops_add := (loops_iff h.pos h.around_le).2 h.loops_eq

/-- A cyclic covering that satisfies `Published.Links.PeriodicCover.IsRotation` is a periodic
diagram. -/
def ofCover (hp : 1 < p) (C : D.CyclicCover Q p) (hC : IsRotation C) : PeriodicCover p D Q where
  pos := one_pos.trans hp
  turn :=
    { toFun := C.deck
      invFun := C.deck^[p - 1]
      left_inv d := by
        rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le, C.deck_iterate]
      right_inv d := by
        rw [← iterate_succ_apply' C.deck, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le,
          C.deck_iterate] }
  proj := C.proj
  turn_rot := C.deck_rot
  turn_edge := C.deck_edge
  turn_pow_eq_iff k d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact C.deck_iterate_eq_iff k d
  turn_mem_ball k d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact hC k d
  proj_surjective := C.proj_surjective
  proj_eq_iff d e := by
    refine ⟨C.exists_iterate d e, ?_⟩
    rintro ⟨k, rfl⟩
    exact (StateCircles.apply_iterate C.proj_deck k d).symm
  proj_rot := C.proj_rot
  proj_edge := C.proj_edge
  isOver_proj := C.proj_isOver
  around := C.fixedLoops
  around_le := C.fixedLoops_le
  loops_eq := (loops_iff (one_pos.trans hp) C.fixedLoops_le).1 C.loops_add

/-- **Periodic diagrams are cyclic coverings.** For `p > 1` the periodic diagrams
`Published.LinkDiagram.PeriodicCover p D Q` are the cyclic coverings `Diagram.PD.CyclicCover D Q p`
that come from a rotation. The symmetry, the projection and the number of invariant components
without crossings are the same. -/
def equiv (hp : 1 < p) : PeriodicCover p D Q ≃ {C : D.CyclicCover Q p // IsRotation C} where
  toFun h := ⟨toCover h, h.turn_mem_ball⟩
  invFun C := ofCover hp C.1 C.2
  left_inv h := by
    obtain ⟨_, turn, _⟩ := h
    simp only [toCover, ofCover, PeriodicCover.mk.injEq, and_true]
    exact Equiv.ext fun _ ↦ rfl
  right_inv _ := rfl

/-- A crossing lies in the piece of another one if a chain of arcs joins them. -/
lemma mem_ball_iff (c c' : D.Crossing) :
    c' ∈ D.ball c D.numCrossings ↔ Relation.ReflTransGen D.toRaw.Adj c c' := by
  rw [← D.ball_toRaw]
  exact D.toRaw.mem_ball_iff c c'

/-- The symmetry of a cyclic covering takes arcs to arcs. -/
lemma adj_deckCrossing (C : D.CyclicCover Q p) {c c' : D.Crossing} (h : D.toRaw.Adj c c') :
    D.toRaw.Adj (C.deckCrossing c) (C.deckCrossing c') := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨(C.deck (c, i)).2, ?_⟩
  have h1 : C.deck (c, i) = (C.deckCrossing c, (C.deck (c, i)).2) := Prod.ext (C.deck_fst _) rfl
  change (D.edge (C.deckCrossing c, (C.deck (c, i)).2)).1 = C.deckCrossing (D.edge (c, i)).1
  rw [← h1, ← C.deck_edge, C.deck_fst]

/-- If some power of the symmetry keeps a piece, then so do its powers. -/
lemma iterate_mul_mem_ball (C : D.CyclicCover Q p) {k : ℕ} {d : D.Dart}
    (h : (C.deck^[k] d).1 ∈ D.ball d.1 D.numCrossings) (j : ℕ) :
    (C.deck^[k * j] d).1 ∈ D.ball d.1 D.numCrossings := by
  rw [mem_ball_iff, C.deck_iterate_fst] at h ⊢
  induction j with
  | zero => exact .refl
  | succ j ih =>
    refine ih.trans ?_
    rw [Nat.mul_succ, iterate_add_apply]
    have hstep (m : ℕ) : Relation.ReflTransGen D.toRaw.Adj (C.deckCrossing^[m] d.1)
        (C.deckCrossing^[m] (C.deckCrossing^[k] d.1)) := by
      induction m with
      | zero => exact h
      | succ m ihm =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact Relation.ReflTransGen.lift C.deckCrossing (fun _ _ ↦ adj_deckCrossing C) _ _ ihm
    exact hstep _

/-- **Coverings of prime order.** A cyclic covering of prime order comes from a rotation. -/
theorem isRotation_of_prime (hp : p.Prime) (C : D.CyclicCover Q p) : IsRotation C :=
  fun k d hk hd ↦ by
    obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((hp.coprime_iff_not_dvd.2 hk).symm) hp.one_lt
    have h1 := iterate_mul_mem_ball C hd j
    rwa [← IsPeriodicPt.iterate_mod_apply (C.deck_iterate d), hj] at h1

/-- **Periodic diagrams of prime period.** For a prime `p` the periodic diagrams
`Published.LinkDiagram.PeriodicCover p D Q` are the cyclic coverings
`Diagram.PD.CyclicCover D Q p`. -/
def equivOfPrime (hp : p.Prime) : PeriodicCover p D Q ≃ D.CyclicCover Q p :=
  (equiv hp.one_lt).trans (Equiv.subtypeUnivEquiv (isRotation_of_prime hp))

end Published.Links.PeriodicCover
