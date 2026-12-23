import Canon.Lemmas.Links.Proofs.Virtual.TangleDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Splice
import Canon.Published.Virtual.PartialClosure

/-!
# Joining pairs of ends of a virtual tangle diagram

`Canon.VirtualTangleDiagram.joinPairs m` joins the last `m` pairs of ends of a code, each of an
incoming and an outgoing end. `Published.Virtual.TangleDiagram.partialClosure m` joins the last `m`
outgoing ends of a diagram to its last `m` incoming ends, in order. The two operations agree if the
incoming and the outgoing ends of the code are numbered in the order of the pairs.

## Main definitions

* `Published.Links.PartialClosure.addPairs`: the numbering of the incoming and the outgoing ends of
  a code in which the ends of the pairs come last.

## Main results

* `Published.Links.PartialClosure.toDiagram_joinPairs`: the operations agree.
-/

open Canon DirectedCircuitAlgebra DirectedCircuitAlgebra.WiringDiagram Published.Virtual
open Published.Links.VirtualTangle VirtualTangleDiagram

namespace Published.Links.PartialClosure

/-! ### Wiring diagrams with strands closed -/

section Wiring

variable {p q m : ℕ} {ι : Type} [Fintype ι] {t : ℕ × ℕ}

theorem closingDiagram_castAdd (b : Fin q) :
    (closingDiagram p q m).arc (.inr ⟨0, Fin.castAdd m b⟩) = .inl b := by
  simp [closingDiagram]

theorem closingDiagram_natAdd (k : Fin m) :
    (closingDiagram p q m).arc (.inr ⟨0, Fin.natAdd q k⟩) = .inr ⟨0, Fin.natAdd p k⟩ := by
  simp [closingDiagram]

/-- The points of a wiring diagram, after it has been put into the one input of another one. -/
def overUnit {k l : ℕ} : Fin k ⊕ (Σ _ : ι, Fin l) → Fin k ⊕ (Σ _ : Σ _ : Fin 1, ι, Fin l) :=
  Sum.map id fun y => ⟨⟨0, y.1⟩, y.2⟩

/-- Two wiring diagrams of which one is the other with its inputs over one input. -/
theorem eq_reindex {out : ℕ × ℕ} {D : WiringDiagram (fun _ : ι => t) out}
    {D' : WiringDiagram (fun _ : Σ _ : Fin 1, ι => t) out}
    (h : ∀ x, D'.arc (overUnit x) = overUnit (D.arc x)) (hc : D'.circles = D.circles) :
    D' = D.reindex (sigmaUnitLeft ι) := by
  refine eq_of_arc_circles (fun x => ?_) hc
  let r (k l : ℕ) := (Equiv.refl (Fin k)).sumCongr
    (Equiv.sigmaCongrLeft' (β := fun _ : ι => Fin l) (sigmaUnitLeft ι))
  have hr (k l : ℕ) (y) : r k l y = overUnit y := by rcases y with y | y <;> rfl
  obtain ⟨y, rfl⟩ := (r _ _).surjective x
  refine (congrArg D'.arc (hr _ _ y)).trans ((h y).trans ?_)
  exact ((congrArg (fun z => r _ _ (D.arc z)) ((r _ _).symm_apply_apply y)).trans (hr _ _ _)).symm

variable (W : WiringDiagram (fun _ : ι => t) (p + m, q + m))

/-- One step of a walk through the composite of `closingDiagram p q m` with `W`. -/
def step := Sum.elim Sum.inl fun g => glue (closingDiagram p q m) (fun _ => W) (Sum.inr g)

/-- The end of an arc of `W` as a point of the composite. -/
def follow : Fin (q + m) ⊕ (Σ _ : ι, Fin t.1) → (Fin q ⊕ Σ _ : Σ _ : Fin 1, ι, Fin t.1) ⊕
    ((Σ _ : Fin 1, Fin (q + m)) ⊕ (Σ _ : Fin 1, Fin (p + m))) :=
  Sum.elim (fun b => .inr (.inl ⟨0, b⟩)) fun y => .inl (.inr ⟨⟨0, y.1⟩, y.2⟩)

theorem step_follow (y : Fin q ⊕ Σ _ : ι, Fin t.1) :
    step W (follow (p := p) (Sum.map (Fin.castAdd m) id y)) = .inl (overUnit y) := by
  rcases y with b | y
  · exact (glue_inr_inl _ _ _).trans (congrArg (Sum.elim _ _) (closingDiagram_castAdd b))
  · rfl

theorem step_follow_natAdd (k : Fin m) :
    (step W)^[2] (follow (.inl (Fin.natAdd q k))) = follow (W.arc (.inl (Fin.natAdd p k))) := by
  have h : step W (follow (.inl (Fin.natAdd q k))) = .inr (.inr ⟨0, Fin.natAdd p k⟩) :=
    (glue_inr_inl _ _ _).trans (congrArg (Sum.elim _ _) (closingDiagram_natAdd k))
  exact (congrArg (step W) h).trans (glue_inr_inr (closingDiagram p q m) (fun _ => W) 0 _)

theorem exists_iterate_step (x : Fin p ⊕ Σ _ : ι, Fin t.2) :
    ∃ j, (step W)^[j] (glue (closingDiagram p q m) (fun _ => W) (.inl (overUnit x))) =
      follow (W.arc (Sum.map (Fin.castAdd m) id x)) := by
  rcases x with a | x
  · exact ⟨1, glue_inr_inr _ _ 0 _⟩
  · exact ⟨0, glue_inl_inr _ _ 0 _ _⟩

variable {W}

/-- An arc that does not meet the closed strands remains. -/
theorem comp_arc_of_arc {x : Fin p ⊕ Σ _ : ι, Fin t.2} {y : Fin q ⊕ Σ _ : ι, Fin t.1}
    (h : W.arc (Sum.map (Fin.castAdd m) id x) = Sum.map (Fin.castAdd m) id y) :
    ((closingDiagram p q m).comp fun _ => W).arc (overUnit x) = overUnit y := by
  obtain ⟨j, hj⟩ := exists_iterate_step W x
  refine walkEquiv_eq_of_iterate _ _ _ (1 + j) ?_
  rw [Function.iterate_add_apply]
  exact (congrArg (step W) (hj.trans (congrArg follow h))).trans (step_follow W y)

/-- An arc that ends at a closed strand is continued by the arc that starts there. -/
theorem comp_arc_of_arc_of_arc {x : Fin p ⊕ Σ _ : ι, Fin t.2} {y : Fin q ⊕ Σ _ : ι, Fin t.1}
    {k : Fin m} (h : W.arc (Sum.map (Fin.castAdd m) id x) = .inl (Fin.natAdd q k))
    (h' : W.arc (.inl (Fin.natAdd p k)) = Sum.map (Fin.castAdd m) id y) :
    ((closingDiagram p q m).comp fun _ => W).arc (overUnit x) = overUnit y := by
  obtain ⟨j, hj⟩ := exists_iterate_step W x
  refine walkEquiv_eq_of_iterate _ _ _ (1 + (2 + j)) ?_
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  refine (congrArg (step W) (Eq.trans ?_ (congrArg follow h'))).trans (step_follow W y)
  exact (congrArg (step W)^[2] (hj.trans (congrArg follow h))).trans (step_follow_natAdd W k)

/-- If no arc joins two closed strands, there are no new circles. -/
theorem cycleCount_closingDiagram
    (h : ∀ k : Fin m, ∃ y, W.arc (.inl (Fin.natAdd p k)) = Sum.map (Fin.castAdd m) id y) :
    cycleCount (glue (closingDiagram p q m) fun _ => W) = 0 := by
  have key (z) : ∃ j, ((step W)^[j] (follow z)).isLeft := by
    rcases z with b | z
    · induction b using Fin.addCases with
      | left b => exact ⟨1, congrArg Sum.isLeft (step_follow W (.inl b))⟩
      | right k =>
        obtain ⟨y, hy⟩ := h k
        exact ⟨3, congrArg Sum.isLeft ((congrArg (step W) ((step_follow_natAdd W k).trans
          (congrArg follow hy))).trans (step_follow W y))⟩
    · exact ⟨0, rfl⟩
  refine cycleCount_eq_zero _ ?_
  rintro (⟨i, b⟩ | ⟨i, a⟩) <;> obtain rfl := Subsingleton.elim i 0
  · exact key (.inl b)
  · obtain ⟨j, hj⟩ := key (W.arc (.inl a))
    exact ⟨j + 1, (congrArg (fun x => ((step W)^[j] x).isLeft) (glue_inr_inr _ _ 0 _)).trans hj⟩

end Wiring

section Closure

variable {p q m n : ℕ}

/-- Closing one strand and then `m` more is closing `m + 1` strands. -/
theorem closingDiagram_comp :
    (closingDiagram p q m).comp (fun _ => closingDiagram (p + m) (q + m) 1) =
      (closingDiagram p q (m + 1)).reindex (sigmaUnitLeft (Fin 1)) := by
  refine eq_reindex (ι := Fin 1) (t := (p + (m + 1), q + (m + 1))) (fun x => ?_) ?_
  · rcases x with a | ⟨k, c⟩
    · exact comp_arc_of_arc (t := (p + (m + 1), q + (m + 1))) (x := .inl a)
        (y := .inr ⟨0, Fin.castAdd (m + 1) a⟩) rfl
    · obtain rfl := Subsingleton.elim k 0
      induction c using Fin.addCases with
      | left b =>
        rw [closingDiagram_castAdd]
        exact comp_arc_of_arc (t := (p + (m + 1), q + (m + 1)))
          (x := .inr ⟨0, Fin.castAdd (m + 1) b⟩) (closingDiagram_castAdd (Fin.castAdd m b))
      | right k =>
        rw [closingDiagram_natAdd]
        induction k using Fin.lastCases with
        | last =>
          exact comp_arc_of_arc (t := (p + (m + 1), q + (m + 1)))
            (x := .inr ⟨0, Fin.natAdd q (Fin.last m)⟩) (y := .inr ⟨0, Fin.natAdd p (Fin.last m)⟩)
            (closingDiagram_natAdd (p := p + m) (q := q + m) (0 : Fin 1))
        | cast k =>
          exact comp_arc_of_arc_of_arc (t := (p + (m + 1), q + (m + 1)))
            (x := .inr ⟨0, Fin.natAdd q k.castSucc⟩) (y := .inr ⟨0, Fin.natAdd p k.castSucc⟩)
            (closingDiagram_castAdd (p := p + m) (Fin.natAdd q k)) rfl
  · rw [comp_circles, cycleCount_closingDiagram (t := (p + (m + 1), q + (m + 1)))
      (W := closingDiagram (p + m) (q + m) 1) fun k => ⟨.inr ⟨0, Fin.natAdd p k.castSucc⟩, rfl⟩]
    rfl

theorem partialClosure_zero (T : TangleDiagram p q) :
    TangleDiagram.partialClosure (p := p) (q := q) 0 T = T := by
  have h : closingDiagram p q 0 = WiringDiagram.id (p, q) := by
    refine eq_of_arc_circles (fun x => ?_) rfl
    rcases x with a | ⟨i, b⟩
    · rfl
    · obtain rfl := Subsingleton.elim i 0
      exact closingDiagram_castAdd (m := 0) b
  exact (congrArg (fun D => (Free Crossing).act D fun _ => T) h).trans ((Free Crossing).act_id _ T)

theorem partialClosure_succ (T : TangleDiagram (p + (m + 1)) (q + (m + 1))) :
    T.partialClosure (m + 1) =
      (TangleDiagram.partialClosure (p := p + m) (q := q + m) 1 T).partialClosure m := by
  refine ((Free Crossing).act_reindex (sigmaUnitLeft (Fin 1)) (closingDiagram p q (m + 1))
    fun _ => T).symm.trans ?_
  rw [← closingDiagram_comp]
  exact (Free Crossing).act_comp _ _ _

/-- The partial closure of a wiring of crossings. -/
theorem partialClosure_mk {W : WiringDiagram (fun _ : Fin n => (2, 2)) (p + m, q + m)}
    {W' : WiringDiagram (fun _ : Fin n => (2, 2)) (p, q)} (g : Fin n → Crossing 2 2)
    (h : (closingDiagram p q m).comp (fun _ => W) = W'.reindex (sigmaUnitLeft (Fin n))) :
    TangleDiagram.partialClosure m (p := p) (q := q) (Quot.mk _ ⟨n, fun _ => (2, 2), W, g⟩) =
      Quot.mk _ ⟨n, fun _ => (2, 2), W', g⟩ := by
  refine (freeAct_mk (closingDiagram p q m) (fun _ => (⟨n, fun _ => (2, 2), W, g⟩ :
    FreeTerm Crossing (p + m, q + m))) (sigmaUnitLeft (Fin n)).symm).trans
      (congrArg (Quot.mk _) ?_)
  have h' : FreeTerm.numbered ((closingDiagram p q m).comp fun _ => W)
      (fun c : Σ _ : Fin 1, Fin n => g c.2) (sigmaUnitLeft (Fin n)).symm =
        FreeTerm.numbered W' g (Equiv.refl _) := by
    rw [h]
    exact FreeTerm.numbered_reindex_diagram W' g (sigmaUnitLeft (Fin n)) _
  exact h'.trans (FreeTerm.reindex_refl ⟨n, fun _ => (2, 2), W', g⟩)

end Closure

section Loop

variable {p q : ℕ} {ι : Type} [Fintype ι] {t : ℕ × ℕ}
  {W : WiringDiagram (fun _ : ι => t) (p + 1, q + 1)}

/-- If an arc joins the two ends of the closed strand, there is one new circle. -/
theorem cycleCount_closingDiagram_one (h : W.arc (.inl (Fin.last p)) = .inl (Fin.last q)) :
    cycleCount (glue (closingDiagram p q 1) fun _ => W) = 1 := by
  have h1 : step W (.inr (.inl ⟨0, Fin.last q⟩)) = .inr (.inr ⟨0, Fin.last p⟩) :=
    (glue_inr_inl _ _ _).trans (congrArg (Sum.elim _ _) (closingDiagram_natAdd (0 : Fin 1)))
  have h2 : step W (.inr (.inr ⟨0, Fin.last p⟩)) = .inr (.inl ⟨0, Fin.last q⟩) :=
    (glue_inr_inr _ _ 0 _).trans (congrArg (Sum.elim _ _) h)
  have hr (N : ℕ) : ((step W)^[N] (.inr (.inl ⟨0, Fin.last q⟩))).isRight := by
    have hN : (step W)^[N + N] (.inr (.inl ⟨0, Fin.last q⟩)) = .inr (.inl ⟨0, Fin.last q⟩) := by
      rw [← two_mul, Function.iterate_mul]
      exact Function.iterate_fixed (f := (step W)^[2]) ((congrArg (step W) h1).trans h2) N
    rw [Function.iterate_add_apply] at hN
    rcases hv : (step W)^[N] (.inr (.inl ⟨0, Fin.last q⟩)) with v | g
    · rw [hv, Function.iterate_fixed rfl] at hN
      cases hN
    · rfl
  have hl {g} (k : ℕ) (hk : ((step W)^[k] (.inr g)).isLeft) : ¬ ((step W)^[Fintype.card
      ((Σ _ : Fin 1, Fin (q + 1)) ⊕ (Σ _ : Fin 1, Fin (p + 1)))] (.inr g)).isRight := fun hg =>
    Bool.false_ne_true ((Sum.isLeft_eq_false.2 hg).symm.trans (iterate_card_isLeft _ _ k hk))
  refine cycleCount_eq_one _ (.inl ⟨0, Fin.last q⟩) (hr _) ?_
  rintro (⟨i, b⟩ | ⟨i, a⟩) hg <;> obtain rfl := Subsingleton.elim i 0
  · induction b using Fin.lastCases with
    | last => exact .refl
    | cast b => exact (hl 1 (congrArg Sum.isLeft (step_follow W (.inl b))) hg).elim
  · induction a using Fin.lastCases with
    | last => exact .single h1
    | cast a =>
      have ha : step W (.inr (.inr ⟨0, a.castSucc⟩)) = follow (W.arc (.inl a.castSucc)) :=
        glue_inr_inr _ _ 0 _
      rcases hA : W.arc (.inl a.castSucc) with b | y <;> rw [hA] at ha
      · induction b using Fin.lastCases with
        | last =>
          exact absurd (Sum.inl_injective (W.arc.injective (hA.trans h.symm)))
            (Fin.castSucc_ne_last a)
        | cast b =>
          exact (hl 2 (congrArg Sum.isLeft ((congrArg (step W) ha).trans
            (step_follow W (.inl b)))) hg).elim
      · exact (hl 1 (congrArg Sum.isLeft ha) hg).elim

/-- The wiring diagram in which the last strand has been closed. -/
theorem closingDiagram_one_comp [DecidableEq ι] {W' : WiringDiagram (fun _ : ι => t) (p, q)}
    (h : ∀ x, Sum.map Fin.castSucc id (W'.arc x) =
      if W.arc (Sum.map Fin.castSucc id x) = .inl (Fin.last q) then W.arc (.inl (Fin.last p))
      else W.arc (Sum.map Fin.castSucc id x))
    (hc : W'.circles =
      W.circles + if W.arc (.inl (Fin.last p)) = .inl (Fin.last q) then 1 else 0) :
    (closingDiagram p q 1).comp (fun _ => W) = W'.reindex (sigmaUnitLeft ι) := by
  refine eq_reindex (fun x => ?_) ?_
  · have hx := h x
    split_ifs at hx with h1
    · exact comp_arc_of_arc_of_arc (m := 1) (k := 0) h1 hx.symm
    · exact comp_arc_of_arc (m := 1) hx.symm
  · have h0 : (closingDiagram p q 1).circles = 0 := rfl
    rw [comp_circles, hc, h0, zero_add, Fintype.sum_unique, Nat.add_left_cancel_iff]
    split_ifs with h1
    · exact cycleCount_closingDiagram_one h1
    · refine cycleCount_closingDiagram fun k => ?_
      obtain rfl := Subsingleton.elim k 0
      rcases h2 : W.arc (.inl (Fin.last p)) with b | y
      · induction b using Fin.lastCases with
        | last => exact absurd h2 h1
        | cast b => exact ⟨.inl b, h2⟩
      · exact ⟨.inr y, h2⟩

end Loop

/-! ### Codes with pairs of ends joined -/

variable {b p q n : ℕ} (η : Fin p ⊕ Fin q ≃ Fin b)

/-- The numbering of the ends of a code with one more pair of ends: the incoming end of the pair,
which is its first one if `s` is true, and the outgoing one come last. -/
def addPair (s : Bool) : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (b + 2) :=
  (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans <|
      (η.sumCongr (bif s then finSumFinEquiv else (Equiv.sumComm _ _).trans finSumFinEquiv)).trans
        finSumFinEquiv

theorem addPair_castSucc (s : Bool) (x : Fin p ⊕ Fin q) :
    addPair η s (Sum.map Fin.castSucc Fin.castSucc x) = Fin.castAdd 2 (η x) := by
  rcases x with x | x <;> simp [addPair]

theorem addPair_last (s : Bool) :
    addPair η s (.inl (Fin.last p)) = Fin.natAdd b (bif s then 0 else 1) ∧
      addPair η s (.inr (Fin.last q)) = Fin.natAdd b (bif s then 1 else 0) := by
  cases s <;> simp [addPair] <;> exact ⟨rfl, rfl⟩

theorem place_addPair (s : Bool) (σ : Fin n → Bool)
    (x : (Fin p ⊕ Σ _ : Fin n, Fin 2) ⊕ (Fin q ⊕ Σ _ : Fin n, Fin 2)) :
    place (addPair η s) σ (Sum.map (Sum.map Fin.castSucc id) (Sum.map Fin.castSucc id) x) =
      Sum.map id (Fin.castAdd 2) (place η σ x) := by
  rcases x with (x | x) | (x | x)
  · exact congrArg Sum.inr (addPair_castSucc η s (.inl x))
  · rfl
  · exact congrArg Sum.inr (addPair_castSucc η s (.inr x))
  · rfl

theorem place_last (s : Bool) (σ : Fin n → Bool) :
    place (addPair η s) σ (.inl (.inl (Fin.last p))) = .inr (Fin.natAdd b (bif s then 0 else 1)) ∧
      place (addPair η s) σ (.inr (.inl (Fin.last q))) =
        .inr (Fin.natAdd b (bif s then 1 else 0)) :=
  (addPair_last η s).imp (congrArg Sum.inr) (congrArg Sum.inr)

section JoinEnds

variable (E : VirtualTangleDiagram (b + 2))

theorem jumpEnds_place (s : Bool) (u : Fin (q + 1) ⊕ Σ _ : Fin E.numCrossings, Fin 2) :
    E.jumpEnds (place (addPair η s) E.isPositive (.inr u)) =
      if u = .inl (Fin.last q) then
        E.edge (place (addPair η s) E.isPositive (.inl (.inl (Fin.last p))))
      else place (addPair η s) E.isPositive (.inr u) := by
  obtain ⟨h1, h2⟩ := place_last η s E.isPositive
  split_ifs with h
  · rw [h, h1, h2]
    cases s <;> simp [jumpEnds]
  · refine jumpEnds_of_ne fun j hj => ?_
    have hs : ∀ (s : Bool) (j : Fin 2), j = (bif s then 0 else 1) ∨ j = bif s then 1 else 0 := by
      decide
    rcases hs s j with rfl | rfl
    · exact Sum.inr_ne_inl ((place (addPair η s) E.isPositive).injective (hj.trans h1.symm))
    · exact h (Sum.inr_injective ((place (addPair η s) E.isPositive).injective (hj.trans h2.symm)))

theorem edge_place_last (s : Bool) :
    E.edge (place (addPair η s) E.isPositive (.inl (.inl (Fin.last p)))) =
      place (addPair η s) E.isPositive (.inr (.inl (Fin.last q))) ↔
        E.edge (.inr (Fin.natAdd b 0)) = .inr (Fin.natAdd b 1) := by
  obtain ⟨h1, h2⟩ := place_last η s E.isPositive
  rw [h1, h2]
  cases s
  · constructor <;> exact fun h => (congrArg E.edge h.symm).trans (E.edge_edge _)
  · rfl

variable {E} {η}

theorem isInward_addPair {s : Bool} (hs : E.isInward (Fin.natAdd b 0) = s)
    (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1))
    (h : ∀ x, E.isInward (Fin.castAdd 2 (η x)) = x.isLeft) (x : Fin (p + 1) ⊕ Fin (q + 1)) :
    E.isInward (addPair η s x) = x.isLeft := by
  rw [hs, ne_comm, ← Bool.eq_not] at hE
  rcases x with x | x <;> induction x using Fin.lastCases with
  | last =>
    first | rw [(addPair_last η s).1] | rw [(addPair_last η s).2]
    cases s <;> assumption
  | cast x =>
    first
    | exact (congrArg E.isInward (addPair_castSucc η s (.inl x))).trans (h _)
    | exact (congrArg E.isInward (addPair_castSucc η s (.inr x))).trans (h _)

/-- Joining one pair of ends. -/
theorem toDiagram_joinEnds {s : Bool} (hs : E.isInward (Fin.natAdd b 0) = s)
    (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1))
    (h : ∀ x, (joinEnds E hE).isInward (η x) = x.isLeft) :
    toDiagram η (joinEnds E hE) h = TangleDiagram.partialClosure 1
      (toDiagram (addPair η s) E (isInward_addPair hs hE h)) := by
  have hA := place_arc (addPair η s) E (isInward_addPair hs hE h)
  refine (partialClosure_mk _ (closingDiagram_one_comp (fun x => ?_) ?_)).symm
  · refine Sum.inr_injective ((place (addPair η s) E.isPositive).injective ?_)
    refine (place_addPair η s E.isPositive (.inr (arc η (joinEnds E hE) h x))).trans ?_
    refine (congrArg E.unjoinPlace (place_arc η (joinEnds E hE) h x)).trans ?_
    refine (unjoinPlace_joinPartner _).trans ?_
    refine (congrArg (fun z => E.jumpEnds (E.edge z))
      (place_addPair η s E.isPositive (.inl x)).symm).trans ?_
    refine (congrArg E.jumpEnds (hA (Sum.map Fin.castSucc id x)).symm).trans ?_
    rw [jumpEnds_place, ← hA]
    exact (apply_ite (fun u => place (addPair η s) E.isPositive (.inr u)) _ _ _).symm
  · refine congrArg (E.numFreeCircles + ·) (if_congr ?_ rfl rfl)
    rw [← edge_place_last η E s, ← hA, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
    rfl

end JoinEnds

/-- The numbering of the ends of a code with `m` more pairs of ends: for `j < m` the incoming end of
the pair `j`, which is its first one if `s j` is true, has the number `p + j`, and the outgoing one
has the number `q + j`. -/
def addPairs : ∀ {m : ℕ}, (Fin m → Bool) → (Fin (p + m) ⊕ Fin (q + m) ≃ Fin (b + 2 * m))
  | 0, _ => η
  | _ + 1, s => addPair (addPairs fun j => s j.castSucc) (s (Fin.last _))

variable {η}

theorem isInward_addPairs : ∀ {m : ℕ} {E : VirtualTangleDiagram (b + 2 * m)}
    (hE : ∀ j : Fin m, E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
      E.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩))
    (_ : ∀ x, (joinPairs m E hE).isInward (η x) = x.isLeft) (x : Fin (p + m) ⊕ Fin (q + m)),
    E.isInward (addPairs η (fun j => E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩)) x) = x.isLeft
  | 0, _, _, h, x => h x
  | m + 1, E, hE, h, x =>
    isInward_addPair (E := E) rfl (hE (Fin.last m))
      (isInward_addPairs (fun j => hE j.castSucc) h) x

/-- **Joining pairs of ends.** Let the last ends of a code `E` form `m` pairs of an incoming and an
outgoing end, and let `η` be a numbering of the other incoming and outgoing ends, which always
exists. Then the code `Canon.VirtualTangleDiagram.joinPairs m E` has as its diagram the partial
closure `Published.Virtual.TangleDiagram.partialClosure m` of the diagram of `E`. -/
theorem toDiagram_joinPairs : ∀ {m : ℕ} {E : VirtualTangleDiagram (b + 2 * m)}
    (hE : ∀ j : Fin m, E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
      E.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩))
    (h : ∀ x, (joinPairs m E hE).isInward (η x) = x.isLeft),
    toDiagram η (joinPairs m E hE) h = TangleDiagram.partialClosure m
      (toDiagram (addPairs η fun j => E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩)) E
        (isInward_addPairs hE h))
  | 0, _, _, _ => (partialClosure_zero _).symm
  | m + 1, E, hE, h => (toDiagram_joinPairs (fun j => hE j.castSucc) h).trans <|
      (congrArg (TangleDiagram.partialClosure m)
        (toDiagram_joinEnds (E := E) rfl (hE (Fin.last m)) _)).trans (partialClosure_succ _).symm

end Published.Links.PartialClosure
