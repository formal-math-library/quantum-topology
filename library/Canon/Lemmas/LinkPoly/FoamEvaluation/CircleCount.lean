/-
The circles of two pigments counted by a successor permutation.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding
import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity

/-!
# The circles of two pigments as cycles of a permutation

The binding at a thick side runs from the head of the side to its tail.  If no two circle sides
of two pigments leave one point or enter one point, and a circle side leaves every point that
one enters, the sides have a successor permutation, and its cycles are the circles.  If moreover
a side and its successor are positive together, every circle is positive or negative.

* `GlFoam.Colouring.exists_circleSucc`: the successor permutation on a class of circle sides
  that is closed under succession.
* `GlFoam.Colouring.ncard_circles_eq_card_cycles`: the circles inside such a class are the
  cycles of the permutation.
* `GlFoam.Colouring.card_quot_meet_circleSides`: circle sides that meet, as cycles.
* `GlFoam.Colouring.positiveCircleCount_eq_card_cycles`: positive circles as cycles.
* `GlFoam.Colouring.positiveCircleCount_add_swap`: every circle is positive for exactly one of
  the two orders of the pigments.
-/

namespace GlFoam

open Triangulation

namespace Colouring

variable {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F) {i j : Fin N}

/-- The circle sides do not depend on the order of the two pigments. -/
theorem isCircleSide_swap (s : F.Side) : c.IsCircleSide j i s ↔ c.IsCircleSide i j s :=
  and_congr_right fun _ => or_comm

/-- A circle side is positive for exactly one of the two orders of the pigments. -/
theorem isPositiveSide_swap_iff_not {s : F.Side}
    (hs : c.IsCircleSide i j s) :
    c.IsPositiveSide j i s ↔ ¬ c.IsPositiveSide i j s := by
  have hd := Finset.disjoint_left.1 (c.disjoint_pigments_thin hs.1)
  have h1 := @hd i
  have h2 := @hd j
  have h3 := hs.2
  simp only [IsPositiveSide]; tauto

/-- The ends of a circle side are joined in the graph of the circles. -/
theorem circleGraph_adj {s : F.Side} (hs : c.IsCircleSide i j s) :
    (c.circleGraph i j).Adj (tail F.vertex s) (head F.vertex s) :=
  (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨s, hs, rfl⟩, Foam.tail_ne_head s⟩

/-- The connected component of the two ends of a circle side is one. -/
theorem circleComponent_head {s : F.Side} (hs : c.IsCircleSide i j s) :
    (c.circleGraph i j).connectedComponentMk (head F.vertex s) =
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s) :=
  SimpleGraph.ConnectedComponent.sound (c.circleGraph_adj hs).symm.reachable

/-- A class of circle sides closed under succession has a successor permutation. -/
theorem exists_circleSucc (P : F.Side → Prop)
    (htail : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      tail F.vertex s = tail F.vertex s' → s = s')
    (hstep : ∀ s, c.IsCircleSide i j s → ∃ s', c.IsCircleSide i j s' ∧
      head F.vertex s' = tail F.vertex s)
    (hP : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s' = tail F.vertex s → (P s ↔ P s')) :
    ∃ σ : Equiv.Perm {s // c.IsCircleSide i j s ∧ P s},
      ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1 := by
  let E := {s // c.IsCircleSide i j s ∧ P s}
  refine exists_successor_perm (E := E) (s := fun x => head F.vertex x.1)
    (t := fun x => tail F.vertex x.1)
    (fun x y h => Subtype.ext (htail _ _ x.2.1 y.2.1 h)) fun x => ?_
  obtain ⟨s', hs', he⟩ := hstep _ x.2.1
  exact ⟨⟨s', hs', (hP _ _ x.2.1 hs' he).1 x.2.2⟩, he⟩

/-- **Circles are cycles.**  For a class `P` of circle sides with a successor permutation, the
circles all of whose sides lie in `P` are as many as the cycles of the permutation. -/
theorem ncard_circles_eq_card_cycles (P : F.Side → Prop)
    (hhead : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s = head F.vertex s' → s = s')
    (htail : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      tail F.vertex s = tail F.vertex s' → s = s')
    (σ : Equiv.Perm {s // c.IsCircleSide i j s ∧ P s})
    (hσ : ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1) :
    Set.ncard {C : (c.circleGraph i j).ConnectedComponent |
        (∃ s, c.IsCircleSide i j s ∧
          (c.circleGraph i j).connectedComponentMk (tail F.vertex s) = C) ∧
        ∀ s, c.IsCircleSide i j s →
          (c.circleGraph i j).connectedComponentMk (tail F.vertex s) = C → P s} =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  let mk : {s // c.IsCircleSide i j s ∧ P s} → (c.circleGraph i j).ConnectedComponent :=
    fun x => (c.circleGraph i j).connectedComponentMk (tail F.vertex x.1)
  have hmk : ∀ x y, σ.SameCycle x y → mk x = mk y := fun x y h =>
    Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun u v => mk u = mk v)
      ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun u => by
        show (c.circleGraph i j).connectedComponentMk (tail F.vertex u.1) = _
        rw [← hσ u]
        exact c.circleComponent_head (σ u).2.1) h
  have walk : ∀ (x : {s // c.IsCircleSide i j s ∧ P s}) (v : α),
      (c.circleGraph i j).Reachable (tail F.vertex x.1) v →
        ∃ y, σ.SameCycle x y ∧ tail F.vertex y.1 = v := by
    intro x v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ⟨x, .refl _ _, rfl⟩
    | @tail v w _ hadj ih =>
      obtain ⟨y, hxy, rfl⟩ := ih
      obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := htail u y.1 hu y.2.1 h1
        obtain ⟨z, rfl⟩ := σ.surjective y
        exact ⟨z, hxy.trans (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)),
          (hσ z).symm.trans h2⟩
      · obtain rfl := hhead u (σ y).1 hu (σ y).2.1 (h2.trans (hσ y).symm)
        exact ⟨σ y, hxy.trans (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)), h1⟩
  have honly : ∀ x s, c.IsCircleSide i j s →
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s) = mk x →
      ∃ y, σ.SameCycle x y ∧ y.1 = s := by
    intro x s hs h
    obtain ⟨y, hxy, hy⟩ := walk x _ (SimpleGraph.ConnectedComponent.exact h.symm)
    exact ⟨y, hxy, htail _ _ y.2.1 hs hy⟩
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_eq_of_bijective
    (Quotient.lift (fun x => ⟨mk x, ⟨x.1, x.2.1, rfl⟩, fun s hs h => ?_⟩)
      fun x y h => Subtype.ext (hmk x y h)) ⟨?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := honly x s hs h
    exact y.2.2
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y =>
        intro h
        obtain ⟨z, hxz, hz⟩ := honly x y.1 y.2.1 (Subtype.ext_iff.1 h).symm
        exact Quotient.sound (Subtype.ext hz ▸ hxz)
  · rintro ⟨C, ⟨s, hs, rfl⟩, hall⟩
    exact ⟨Quotient.mk _ ⟨s, hs, hall s hs rfl⟩, rfl⟩

/-- The positive circles of two pigments are as many as the cycles of the successor permutation
on the positive circle sides. -/
theorem positiveCircleCount_eq_card_cycles
    (hhead : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s = head F.vertex s' → s = s')
    (htail : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      tail F.vertex s = tail F.vertex s' → s = s')
    (σ : Equiv.Perm {s // c.IsCircleSide i j s ∧ c.IsPositiveSide i j s})
    (hσ : ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1) :
    c.positiveCircleCount i j =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  c.ncard_circles_eq_card_cycles _ hhead htail σ hσ

/-- The classes of circle sides with a common end, in a class `P` of circle sides with a
successor permutation, are as many as the cycles of the permutation. -/
theorem card_quot_meet_circleSides (P : F.Side → Prop)
    (hhead : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s = head F.vertex s' → s = s')
    (htail : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      tail F.vertex s = tail F.vertex s' → s = s')
    (σ : Equiv.Perm {s // c.IsCircleSide i j s ∧ P s})
    (hσ : ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1) :
    Nat.card (Quot fun x y : {s // c.IsCircleSide i j s ∧ P s} =>
        ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  refine card_quot_meet_eq_card_cycles (s := fun x => head F.vertex x.1)
    (t := fun x => tail F.vertex x.1) (fun x y h => Subtype.ext (hhead _ _ x.2.1 y.2.1 h))
    (fun x y h => Subtype.ext (htail _ _ x.2.1 y.2.1 h)) σ hσ _ ?_ fun x => ?_
  · rintro x y ⟨v, hx, hy⟩
    exact ⟨v, (Sym2.mem_iff.1 hx).symm.imp Eq.symm Eq.symm,
      (Sym2.mem_iff.1 hy).symm.imp Eq.symm Eq.symm⟩
  · exact ⟨tail F.vertex x.1, Sym2.mem_mk_left _ _, hσ x ▸ Sym2.mem_mk_right _ _⟩

/-- Every circle of `i` and `j` is positive for exactly one of the orders `(i, j)` and `(j, i)`:
the two counts of positive circles add up to the number of cycles of the successor permutation
on all circle sides. -/
theorem positiveCircleCount_add_swap
    (hhead : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s = head F.vertex s' → s = s')
    (htail : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      tail F.vertex s = tail F.vertex s' → s = s')
    (hstep : ∀ s, c.IsCircleSide i j s → ∃ s', c.IsCircleSide i j s' ∧
      head F.vertex s' = tail F.vertex s)
    (hpos : ∀ s s', c.IsCircleSide i j s → c.IsCircleSide i j s' →
      head F.vertex s' = tail F.vertex s →
      (c.IsPositiveSide i j s ↔ c.IsPositiveSide i j s'))
    (σ : Equiv.Perm {s // c.IsCircleSide i j s})
    (hσ : ∀ x, head F.vertex (σ x).1 = tail F.vertex x.1) :
    c.positiveCircleCount i j + c.positiveCircleCount j i =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  classical
  let e : {s // c.IsCircleSide i j s} ≃
      {s // c.IsCircleSide i j s ∧ c.IsPositiveSide i j s} ⊕
        {s // c.IsCircleSide j i s ∧ c.IsPositiveSide j i s} :=
    (Equiv.sumCompl fun x : {s // c.IsCircleSide i j s} =>
        c.IsPositiveSide i j x.1).symm.trans <|
      Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter _ _) <|
        (Equiv.subtypeSubtypeEquivSubtypeInter _ fun s =>
          ¬ c.IsPositiveSide i j s).trans <|
          Equiv.subtypeEquivRight fun s => by
            rw [c.isCircleSide_swap (i := i) (j := j)]
            exact and_congr_right fun hs => (c.isPositiveSide_swap_iff_not hs).symm
  have he : ∀ x, Sum.elim Subtype.val Subtype.val (e x) = x.1 := by
    intro x
    by_cases hx : c.IsPositiveSide i j x.1
    · simp [e, Equiv.sumCompl, hx]
    · simp [e, Equiv.sumCompl, hx]
  obtain ⟨σ₁, hσ₁⟩ := c.exists_circleSucc _ htail hstep hpos
  have hcs := c.isCircleSide_swap (i := i) (j := j)
  have hhead' : ∀ s s', c.IsCircleSide j i s → c.IsCircleSide j i s' →
      head F.vertex s = head F.vertex s' → s = s' :=
    fun s s' hs hs' => hhead s s' ((hcs s).1 hs) ((hcs s').1 hs')
  have htail' : ∀ s s', c.IsCircleSide j i s → c.IsCircleSide j i s' →
      tail F.vertex s = tail F.vertex s' → s = s' :=
    fun s s' hs hs' => htail s s' ((hcs s).1 hs) ((hcs s').1 hs')
  have hpos' : ∀ s s', c.IsCircleSide j i s → c.IsCircleSide j i s' →
      head F.vertex s' = tail F.vertex s →
      (c.IsPositiveSide j i s ↔ c.IsPositiveSide j i s') := by
    intro s s' hs hs' h
    rw [hcs] at hs hs'
    rw [c.isPositiveSide_swap_iff_not hs,
      c.isPositiveSide_swap_iff_not hs', hpos s s' hs hs' h]
  obtain ⟨σ₂, hσ₂⟩ := c.exists_circleSucc _ htail' (fun s hs => by
    obtain ⟨s', hs', h⟩ := hstep s ((hcs s).1 hs)
    exact ⟨s', (hcs s').2 hs', h⟩) hpos'
  rw [c.positiveCircleCount_eq_card_cycles hhead htail σ₁ hσ₁,
    c.positiveCircleCount_eq_card_cycles hhead' htail' σ₂ hσ₂,
    ← Equiv.Perm.card_cycles_sumCongr]
  refine Equiv.Perm.card_cycles_eq_of_equiv e.symm fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.symm_apply_apply]
  refine Subtype.ext (hhead _ _ (Subtype.prop _) (σ x).2 ?_)
  rw [hσ, ← he, Equiv.apply_symm_apply, ← he x]
  rcases e x with u | u
  exacts [hσ₁ u, hσ₂ u]

end Colouring

end GlFoam
