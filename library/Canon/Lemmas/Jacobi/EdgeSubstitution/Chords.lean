/-
Chord diagrams with a two-legged series in their edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Stu
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.OfChordSpace

/-!
# Chord diagrams with a two-legged series in their edges

Each chord is a component of degree one, so a series is put once into each chord.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] {n : ℕ} (Γ : Diagram V L)
  (c : Fin n → HalfEdge V L)

/-- The two ends of an edge with one cut. -/
theorem cut_pair_self {i : Fin n} {l : List (Fin n)} (hl : l.Nodup) (hi : i ∈ l)
    (h : ∀ j ∈ l, j ≠ i → c j ≠ c i ∧ c j ≠ Γ.pair (c i)) :
    (Γ.cut c l).pair (Sum.map id Sum.inl (c i)) = Sum.inr (Sum.inr (i, 1)) ∧
      (Γ.cut c l).pair (Sum.map id Sum.inl (Γ.pair (c i))) = Sum.inr (Sum.inr (i, 0)) := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have hold : ∀ y, c j ≠ y → cutSwap c j (Sum.map id Sum.inl y) = Sum.map id Sum.inl y :=
      fun y hy => Equiv.swap_apply_of_ne_of_ne (old_injective.ne hy.symm) (map_inl_ne_inr _ _)
    rw [cut_cons]
    by_cases hij : i = j
    · subst hij
      have hne : ∀ m ∈ l, m ≠ i := fun m hm e => hl.1 (e ▸ hm)
      have hnew : cutSwap c i (Sum.inr (Sum.inr (i, 1))) = Sum.inr (Sum.inr (i, 1)) :=
        swap_inr _ (by simp)
      have e1 : cutSwap c i (Sum.inr (Sum.inr (i, 0))) = Sum.map id Sum.inl (c i) :=
        Equiv.swap_apply_right _ _
      have e2 : cutSwap c i (Sum.map id Sum.inl (c i)) = Sum.inr (Sum.inr (i, 0)) :=
        Equiv.swap_apply_left _ _
      constructor
      · conv_lhs => rw [← e1]
        rw [map_pair_apply, cut_pair_new _ _ hl.1]
        exact hnew
      · conv_lhs => rw [← hold (Γ.pair (c i)) (Γ.pair_ne _).symm]
        have h1 := fun m hm => h m (List.mem_cons_of_mem _ hm) (hne m hm)
        rw [map_pair_apply, Γ.cut_pair_of_ne c (fun m hm => (h1 m hm).2)
          (fun m hm => by rw [Γ.pair_pair]; exact (h1 m hm).1), Γ.pair_pair, e2]
    · have hj := h j List.mem_cons_self (Ne.symm hij)
      have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hij
      have hnew : ∀ b, cutSwap c j (Sum.inr (Sum.inr (i, b))) = Sum.inr (Sum.inr (i, b)) :=
        fun b => swap_inr _ (by simp [hij])
      obtain ⟨e1, e2⟩ := ih hl.2 hi' fun m hm => h m (List.mem_cons_of_mem _ hm)
      constructor
      · conv_lhs => rw [← hold _ hj.1]
        rw [map_pair_apply, e1, hnew]
      · conv_lhs => rw [← hold _ hj.2]
        rw [map_pair_apply, e2, hnew]

end Diagram

variable {n : ℕ} (e : Fin (2 * n) ≃ Fin n × Fin 2)

/-- The other end of the chord that ends at a place. -/
def otherEnd (p : Fin (2 * n)) : Fin (2 * n) := e.symm ((e p).1, (e p).2.rev)

theorem otherEnd_involutive : Function.Involutive (otherEnd e) := fun p => by simp [otherEnd]

theorem otherEnd_ne (p : Fin (2 * n)) : otherEnd e p ≠ p := fun h => by
  have h' := congrArg (fun q => (e q).2) h
  simp only [otherEnd, e.apply_symm_apply] at h'
  revert h'
  generalize (e p).2 = b
  fin_cases b <;> simp

/-- The chord diagram whose chords end at the places of one name. -/
def chordsOf : TangleDiagram Unit :=
  pairingTangle (otherEnd e) (otherEnd_involutive e) (otherEnd_ne e) (List.finRange (2 * n))
    (List.nodup_finRange _) List.mem_finRange

/-- The first ends of the chords. -/
def firstEnd (i : Fin n) : HalfEdge (chordsOf e).V (chordsOf e).L := Sum.inr (e.symm (i, 1))

theorem chordsOf_pair (p : Fin (2 * n)) :
    (chordsOf e).graph.pair (Sum.inr p) = Sum.inr (otherEnd e p) := rfl

/-- The ends of one chord are linked. -/
theorem linked_chordsOf_iff (p : Fin (2 * n)) (b : (chordsOf e).V ⊕ (chordsOf e).L) :
    (chordsOf e).graph.Linked (Sum.inr p) b ↔
      ∃ q : Fin (2 * n), b = Sum.inr q ∧ (e q).1 = (e p).1 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨p, rfl, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      obtain ⟨x, hx, rfl⟩ := hbc
      rcases x with ⟨v, i⟩ | x
      · exact absurd hx (by simp [vertexOf])
      · obtain rfl : x = q := Sum.inr_injective hx
        exact ⟨otherEnd e x, rfl, by rw [← hq]; simp [otherEnd]⟩
  · rintro ⟨q, rfl, hq⟩
    by_cases hpq : q = p
    · rw [hpq]
      exact Linked.refl _ _
    · have h := (chordsOf e).graph.linked_pair (Sum.inr p)
      have e1 : otherEnd e p = q := by
        refine e.injective (Prod.ext ?_ ?_)
        · simp [otherEnd, hq]
        · have hne : (e q).2 ≠ (e p).2 := fun h => hpq (e.injective (Prod.ext hq h))
          simp only [otherEnd, e.apply_symm_apply]
          revert hne
          generalize (e p).2 = a
          generalize (e q).2 = b
          fin_cases a <;> fin_cases b <;> simp
      rw [chordsOf_pair, e1] at h
      exact h

/-- The first ends of the chords lie in each component as many times as its degree. -/
theorem isSpreadByDegree_firstEnd : (chordsOf e).graph.IsSpreadByDegree (firstEnd e) := by
  rintro (v | (p : Fin (2 * n)))
  · exact v.elim0
  · have e1 : {i // (chordsOf e).graph.Linked (Sum.inr p) (vertexOf (firstEnd e i))} ≃
        {i // i = (e p).1} := Equiv.subtypeEquivRight fun i => by
      rw [linked_chordsOf_iff]
      constructor
      · rintro ⟨q, hq, h⟩
        obtain rfl := Sum.inr_injective hq
        rw [← h, e.apply_symm_apply]
      · rintro rfl
        exact ⟨_, rfl, by rw [e.apply_symm_apply]⟩
    have e2 : {q : Fin (2 * n) // (e q).1 = (e p).1} ≃
        {b // (chordsOf e).graph.Linked (Sum.inr p) b} :=
      Equiv.ofBijective (fun q => ⟨Sum.inr q.1, (linked_chordsOf_iff e p _).mpr ⟨q.1, rfl, q.2⟩⟩)
        ⟨fun q q' h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), fun b => by
          obtain ⟨q, hq, hq'⟩ := (linked_chordsOf_iff e p b.1).mp b.2
          exact ⟨⟨q, hq'⟩, Subtype.ext hq.symm⟩⟩
    have e3 : {q : Fin (2 * n) // (e q).1 = (e p).1} ≃ Fin 2 :=
      (e.subtypeEquiv (q := fun x => x.1 = (e p).1) fun _ => Iff.rfl).trans
        { toFun := fun x => x.1.2
          invFun := fun b => ⟨((e p).1, b), rfl⟩
          left_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
          right_inv := fun b => rfl }
    rw [Nat.card_congr e1, Nat.card_congr (e2.symm.trans e3), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_eq, Fintype.card_fin]

/-- A chord diagram with its chords cut is the frame of its word. -/
theorem iso_cutDiagram_chordsOf {c : Fin (2 * n) → Fin n} (hc : ∀ p, (e p).1 = c p) :
    TangleDiagram.Iso (frameKinds n) (chordFrame c)
      ((chordsOf e).cutDiagram (firstEnd e) (List.nodup_finRange n)) := by
  have hpair : ∀ p : Fin (2 * n), ((chordsOf e).graph.cut (firstEnd e) (List.finRange n)).pair
      (Sum.inr (Sum.inl p)) = Sum.inr (Sum.inr (e p)) := fun p => by
    have hoth : ∀ i, otherEnd e (e.symm (i, 1)) = e.symm (i, 0) := fun i => by simp [otherEnd]
    obtain ⟨h1, h0⟩ := (chordsOf e).graph.cut_pair_self (firstEnd e) (i := (e p).1)
      (List.nodup_finRange n) (List.mem_finRange _) fun j _ hj =>
        ⟨fun h => hj (congrArg Prod.fst (e.symm.injective (Sum.inr_injective h))), fun h =>
          hj (congrArg Prod.fst (e.symm.injective ((Sum.inr_injective h).trans (hoth _))))⟩
    have hb : (e p).2 = 0 ∨ (e p).2 = 1 := by
      generalize (e p).2 = b
      fin_cases b <;> simp
    rcases hb with hb | hb
    · have hp : otherEnd e (e.symm ((e p).1, 1)) = p := by
        rw [hoth, e.symm_apply_eq]
        exact Prod.ext rfl hb.symm
      have h0' : ((chordsOf e).graph.cut (firstEnd e) (List.finRange n)).pair
          (Sum.inr (Sum.inl (otherEnd e (e.symm ((e p).1, 1))))) =
        Sum.inr (Sum.inr ((e p).1, 0)) := h0
      rw [hp] at h0'
      exact h0'.trans (congrArg (fun y => Sum.inr (Sum.inr y)) (Prod.ext rfl hb.symm))
    · have hp : e.symm ((e p).1, 1) = p := e.symm_apply_eq.mpr (Prod.ext rfl hb.symm)
      have h1' : ((chordsOf e).graph.cut (firstEnd e) (List.finRange n)).pair
          (Sum.inr (Sum.inl (e.symm ((e p).1, 1)))) = Sum.inr (Sum.inr ((e p).1, 1)) := h1
      rw [hp] at h1'
      exact h1'.trans (congrArg (fun y => Sum.inr (Sum.inr y)) (Prod.ext rfl hb.symm))
  refine Iso.of_pair (D := chordFrame c)
    (E := (chordsOf e).cutDiagram (firstEnd e) (List.nodup_finRange n))
    (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.sumCongr (Equiv.refl _) e) ?_ ?_
  · rintro (⟨v, _⟩ | p | p)
    · exact v.elim
    · exact hpair p
    · exact ((Diagram.pair_eq_iff _).mp (hpair p)).symm
  · rintro (u | i)
    · refine SiteKind.SameLegs.of_eq _ ?_
      have h : ∀ m : List (Fin (2 * n)), (m.map Sum.inl : List (Fin (2 * n) ⊕ Fin n × Fin 2)) =
          (m.map (Sum.inl : _ → Fin (2 * n) ⊕ Fin (2 * n))).map
            (Equiv.sumCongr (Equiv.refl _) e) := fun m => by
        rw [List.map_map]
        rfl
      exact h _
    · have h : ([Sum.inr (i, 0), Sum.inr (i, 1)] : List (Fin (2 * n) ⊕ Fin n × Fin 2)).Perm
          ((((List.finRange (2 * n)).filter fun p => c p = i).map Sum.inr).map
            (Equiv.sumCongr (Equiv.refl _) e)) := by
        refine (List.perm_ext_iff_of_nodup (by simp) (((List.nodup_finRange _).filter _).map
          Sum.inr_injective |>.map (Equiv.injective _))).mpr fun x => ?_
        rcases x with x | ⟨j, b⟩
        · simp
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro h
            have hj : j = i := by
              rcases List.mem_cons.mp h with h | h
              · exact congrArg Prod.fst (Sum.inr_injective h)
              · exact congrArg Prod.fst (Sum.inr_injective (List.mem_singleton.mp h))
            exact ⟨Sum.inr (e.symm (j, b)), ⟨e.symm (j, b), by
              rw [← hc, e.apply_symm_apply, hj], rfl⟩, congrArg Sum.inr (e.apply_symm_apply _)⟩
          · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
            have h' : e p = (j, b) := Sum.inr_injective h
            obtain rfl : j = i := by rw [← hp, ← hc, h']
            fin_cases b <;> simp
      exact h

variable (k : Type*) [Field k] [CharZero k]
  (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))

/-- **A chord diagram with the series in its edges has the series in the place of each chord.** -/
theorem edgeInserted_chordsOf {c : Fin (2 * n) → Fin n} (hc : ∀ p, (e p).1 = c p) (N : ℕ) :
    edgeInserted k β (fun _ => SiteKind.circle) N (chordsOf e) = substitutedChords k β c N := by
  rw [edgeInserted_eq k β _ N (isSpreadByDegree_firstEnd e), substitutedChords]
  exact congrArg _ (congrArg (fun x => cutPairing k (fun _ : Unit => SiteKind.circle) x
    (seriesAtCuts k β n N)) (of_iso (iso_cutDiagram_chordsOf e hc)))

omit [CharZero k] in
/-- The chord diagram of a word. -/
theorem exists_chordsOf {c : Fin (2 * n) → Fin n}
    (h : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ)) :
    ∃ e : Fin (2 * n) ≃ Fin n × Fin 2, (∀ p, (e p).1 = c p) ∧
      ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ h)) =
        of k (fun _ => SiteKind.circle) (chordsOf e) := by
  classical
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight fun y => Fintype.equivFinOfCardEq
      (card_fiber_eq_two_of_isCode c h y)).trans (Equiv.sigmaEquivProd _ _))
  have : IsEmpty (chordsOf e).V := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨e, fun p => rfl, (ofChordSpace_of_mk k h).trans
    (of_circle_eq_chordTangle_of_isEmpty k (chordsOf e) _ (fun p : Fin (2 * n) => (c p : ℕ))
      List.ofFn_eq_map.symm (fun (p q : Fin (2 * n)) hpq => ?_) _).symm⟩
  obtain rfl : otherEnd e p = q := Sum.inr_injective hpq
  change (((e (otherEnd e p)).1 : Fin n) : ℕ) = ((e p).1 : Fin n)
  rw [otherEnd, e.apply_symm_apply]

end Jacobi

end
