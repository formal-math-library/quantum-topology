/-
The sum of the liftings of a Jacobi diagram to a connected covering of its circle respects the
relations between diagrams.
-/
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Published2.Adams.Lift

/-!
# The liftings to a connected covering and the relations between Jacobi diagrams

The sum of the liftings of a Jacobi diagram on a circle to the covering `z ↦ z ^ q` of the circle
does not change when the diagram is replaced by an isomorphic one, and it respects the relations AS
and IHX. It respects the relation STU for `q > 0`; for `q < 0` the lifting of the diagram in which
two legs are merged gets a sign.
-/

noncomputable section

namespace Published2.Adams

open Jacobi ChordCabling TangleSpace TangleDiagram

variable (k : Type*) [CommRing k]

/-- A word read against the orientation for negative `q`. -/
def turn {α : Type*} (q : ℤ) (l : List α) : List α := if q < 0 then l.reverse else l

theorem turn_perm {α : Type*} (q : ℤ) (l : List α) : (turn q l).Perm l := by
  unfold turn
  split_ifs
  · exact List.reverse_perm l
  · exact List.Perm.refl l

theorem turn_map {α β : Type*} (f : α → β) (q : ℤ) (l : List α) :
    turn q (l.map f) = (turn q l).map f := by
  unfold turn
  split_ifs
  · exact List.map_reverse.symm
  · rfl

theorem turn_filterMap {α β : Type*} (f : α → Option β) (q : ℤ) (l : List α) :
    turn q (l.filterMap f) = (turn q l).filterMap f := by
  unfold turn
  split_ifs
  · exact List.filterMap_reverse.symm
  · rfl

theorem turn_isRotated {α : Type*} (q : ℤ) {l l' : List α} (h : l ~r l') :
    turn q l ~r turn q l' := by
  unfold turn
  split_ifs
  · exact List.isRotated_reverse_iff.2 h
  · exact h

theorem liftedLegs_eq (D : TangleDiagram Unit) (q : ℤ) (s : D.L → Fin q.natAbs) :
    liftedLegs D q s = turn q (sheetWord ((D.legs ()).map fun a => (a, s a))) :=
  rfl

theorem lift_eq_setLegs (D : TangleDiagram Unit) (q : ℤ) (s : D.L → Fin q.natAbs) :
    lift D q s = D.setLegs () (liftedLegs D q s) := by
  refine mk_legs_congr _ (funext fun _ => ?_) ..
  exact (setLegs_legs_self D (perm_liftedLegs D q s)).symm

/-- Every leg lies on the circle. -/
theorem mem_legs (D : TangleDiagram Unit) (a : D.L) : a ∈ D.legs () := by
  obtain ⟨_, h⟩ := D.legs_cover a
  exact h

/-- Listing the legs in an order that differs by a rotation does not change the class. -/
theorem of_setLegs_of_isRotated (D : TangleDiagram Unit) {l l' : List D.L} (h : l ~r l') :
    (of k _ (D.setLegs () l) : ClosedSpace k) = of k _ (D.setLegs () l') := by
  by_cases hl : l.Perm (D.legs ())
  · have hl' : l'.Perm (D.legs ()) := h.perm.symm.trans hl
    have hi : Iso (fun _ => SiteKind.circle) (D.setLegs () l) (D.setLegs () l') := by
      refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun _ => ?_⟩
      · have : Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3)))
            (Equiv.refl D.L) = Equiv.refl _ := by
          ext y; rcases y with ⟨v, i⟩ | y <;> rfl
        change D.graph = D.graph.map (Equiv.sumCongr
          (Equiv.prodCongr (Equiv.refl D.V) (Equiv.refl (Fin 3))) (Equiv.refl D.L))
        rw [this, Diagram.map_refl]
      · change List.IsRotated (α := D.L) ((D.setLegs () l').legs ())
          (List.map id ((D.setLegs () l).legs ()))
        rw [setLegs_legs_self D hl, setLegs_legs_self D hl', List.map_id]
        exact h.symm
    exact (of_iso hi).symm
  · have hl' : ¬ l'.Perm (D.legs ()) := fun h' => hl (h.perm.trans h')
    unfold setLegs
    simp only [D.reorder_of_not_perm hl, D.reorder_of_not_perm hl']

/-- The sum of the liftings as a sum over the ways of giving sheets to the letters of a word. -/
theorem sum_of_lift (D : TangleDiagram Unit) (q : ℤ) :
    (∑ s, of k _ (lift D q s) : ClosedSpace k) = liftSum (D.legs ()) fun L =>
      of k _ (D.setLegs () (turn q (sheetWord (p := q.natAbs) L))) := by
  rw [liftSum_of_nodup (D.legs_nodup ()) (mem_legs D)]
  exact Finset.sum_congr rfl fun s _ => by rw [lift_eq_setLegs, liftedLegs_eq]

/-- Isomorphic diagrams have the same sum of liftings. -/
theorem sum_of_lift_iso {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.circle) D E)
    (q : ℤ) : (∑ s, of k _ (lift E q s) : ClosedSpace k) = ∑ s, of k _ (lift D q s) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hr : E.legs () ~r (D.legs ()).map g := hlegs ()
  obtain ⟨n, hn⟩ := hr.symm
  rw [sum_of_lift, sum_of_lift, ← hn, liftSum_rotate (fun l => of k _ (E.setLegs () (turn q l)))
    fun l l' h => of_setLegs_of_isRotated k E (turn_isRotated q h), liftSum_map]
  refine liftSum_congr fun L hL => ?_
  have hL' : (turn q (sheetWord L)).Perm (D.legs ()) :=
    (turn_perm q _).trans ((perm_sheetWord L).trans (List.Perm.of_eq hL))
  rw [sheetWord_map, turn_map]
  refine of_iso ⟨f, g, hgraph, fun _ => ?_⟩
  have hE : ((turn q (sheetWord L)).map g).Perm (E.legs ()) := (hL'.map g).trans hr.perm.symm
  rw [setLegs_legs_self D hL', setLegs_legs_self E hE]
  exact List.IsRotated.refl _

/-- The sum of the liftings respects the relation AS. -/
theorem sum_of_lift_swapSlots (D : TangleDiagram Unit) (q : ℤ) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : (∑ s, of k _ (lift (D.swapSlots v i j) q s) : ClosedSpace k) =
      -∑ s, of k _ (lift D q s) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => of_swapSlots (lift D q s) v hij

/-- The sum of the liftings respects the relation IHX. -/
theorem sum_of_lift_ihx (D : TangleDiagram Unit) (q : ℤ) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    (∑ s, of k _ (lift D q s) : ClosedSpace k) =
      ∑ s, of k _ (lift (D.ihxSwap v w 1 hD (by decide)) q s) +
        ∑ s, of k _ (lift (D.ihxSwap v w 2 hD (by decide)) q s) := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  exact Finset.sum_congr rfl fun s _ => of_ihx (lift D q s) hD hvw

/-- The relation STU for two neighbours in a word in which the legs are listed. -/
theorem of_setLegs_sub (D : TangleDiagram Unit) {a b : D.L} (hab : a ≠ b) {l₁ l₂ : List D.L}
    (h : (l₁ ++ a :: b :: l₂).Perm (D.legs ())) :
    (of k _ (D.setLegs () (l₁ ++ a :: b :: l₂)) - of k _ (D.setLegs () (l₁ ++ b :: a :: l₂)) :
        ClosedSpace k) =
      of k _ ((D.fuse a b hab).setLegs () ((l₁ ++ a :: b :: l₂).filterMap (D.keepLeg b))) := by
  rw [← setLegs_permLegs_swap D () h]
  refine (of_stu (k := k) (κ := fun _ => SiteKind.circle) (D.setLegs () (l₁ ++ a :: b :: l₂)) hab
    (Or.inr rfl) (setLegs_legs_self D h)).symm.trans ?_
  exact congrArg (of k _) (setLegs_fuse D () h a b hab)

/-- The word of the legs on the covering, after a leg is merged into another one. -/
theorem lift_fuse (D : TangleDiagram Unit) (q : ℤ) {a b : D.L} (hab : a ≠ b)
    (s : D.L → Fin q.natAbs) : lift (D.fuse a b hab) q (fun x => s x.1) =
      (D.fuse a b hab).setLegs () ((liftedLegs D q s).filterMap (D.keepLeg b)) := by
  have key : ∀ (T : List D.L) (j : ℕ),
      (T.filterMap (D.keepLeg b)).filter (fun x => (s x.1 : ℕ) = j) =
        (T.filter fun x => (s x : ℕ) = j).filterMap (D.keepLeg b) := fun T j => by
    rw [List.filterMap_filter, List.filter_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    by_cases hx : x = b
    · simp [hx, keepLeg]
    · by_cases hj : (s x : ℕ) = j <;> simp [hx, hj, keepLeg, Option.filter]
  refine (lift_eq_setLegs _ _ _).trans (congrArg ((D.fuse a b hab).setLegs ()) ?_)
  refine Eq.trans (congrArg (turn q) ?_) (turn_filterMap (D.keepLeg b) q _)
  refine (sheetWord_map_mk ((D.fuse a b hab).legs ()) fun x => s x.1).trans ?_
  rw [sheetWord_map_mk, List.filterMap_flatMap]
  exact congrArg (fun f => (List.range q.natAbs).flatMap f) (funext fun j => key _ j)

/-- The relation STU for one way of lifting the legs: a diagram and the diagram with two
neighbouring legs exchanged have the same lifting when these legs lie on different sheets, and
otherwise the difference is the lifting of the diagram with the legs merged, up to the sign
of `q`. -/
theorem of_lift_sub (D : TangleDiagram Unit) (q : ℤ) {a b : D.L} (hab : a ≠ b) {l₁ l₂ : List D.L}
    (hl : D.legs () = l₁ ++ a :: b :: l₂) (s : D.L → Fin q.natAbs) :
    (of k _ (lift D q s) - of k _ (lift (D.permLegs (Equiv.swap a b)) q s) : ClosedSpace k) =
      if s b = s a then (q.sign : k) • of k _ (lift (D.fuse a b hab) q fun x => s x.1)
      else 0 := by
  have hnd : (l₁ ++ a :: b :: l₂).Nodup := hl ▸ D.legs_nodup ()
  have hfix : ∀ l : List D.L, a ∉ l → b ∉ l → l.map (Equiv.swap a b) = l := fun l ha hb =>
    map_eq_self fun x hx => Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hx)) fun e =>
      hb (e ▸ hx)
  have hl' : (D.permLegs (Equiv.swap a b)).legs () = l₁ ++ b :: a :: l₂ := by
    change (D.legs ()).map (Equiv.swap a b) = _
    obtain ⟨-, h2, hdis⟩ := List.nodup_append.1 hnd
    rw [List.nodup_cons, List.nodup_cons] at h2
    rw [hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hfix l₁ (fun h => hdis a h a (by simp) rfl)
        (fun h => hdis b h b (by simp) rfl),
      hfix l₂ (fun h => h2.1 (List.mem_cons_of_mem _ h)) h2.2.1]
  set U := l₁.map fun x => (x, s x) with hU
  set V := l₂.map fun x => (x, s x) with hV
  have h₁ : liftedLegs D q s = turn q (sheetWord (U ++ (a, s a) :: (b, s b) :: V)) := by
    rw [liftedLegs_eq, hl, List.map_append, List.map_cons, List.map_cons]
  have hp₁ : (turn q (sheetWord (U ++ (a, s a) :: (b, s b) :: V))).Perm (D.legs ()) :=
    h₁ ▸ perm_liftedLegs D q s
  have hp₂ : (turn q (sheetWord (U ++ (b, s b) :: (a, s a) :: V))).Perm (D.legs ()) := by
    refine (turn_perm q _).trans ((perm_sheetWord _).trans ?_)
    refine List.Perm.trans ?_ ((perm_sheetWord _).symm.trans ((turn_perm q _).symm.trans hp₁))
    simpa using (List.Perm.swap a b _).append_left _
  have h₂ : lift (D.permLegs (Equiv.swap a b)) q s =
      D.setLegs () (turn q (sheetWord (U ++ (b, s b) :: (a, s a) :: V))) := by
    refine mk_legs_congr _ (funext fun _ => ?_) ..
    refine Eq.trans ?_ (setLegs_legs_self D hp₂).symm
    refine (liftedLegs_eq (D.permLegs (Equiv.swap a b)) q s).trans (congrArg (turn q) ?_)
    refine congrArg sheetWord ((congrArg (List.map fun x => (x, s x)) hl').trans ?_)
    rw [List.map_append, List.map_cons, List.map_cons]
  rw [lift_fuse, lift_eq_setLegs, h₁, h₂]
  split_ifs with h
  · have e₁ := sheetWord_insert U (s a) V [a, b]
    have e₂ := sheetWord_insert U (s a) V [b, a]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append] at e₁ e₂
    rw [h, e₁] at hp₁
    rw [h, e₂] at hp₂
    rw [h, e₁, e₂]
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have ht : ∀ (X Y : List D.L) (x y : D.L),
          turn q (X ++ x :: y :: Y) = Y.reverse ++ y :: x :: X.reverse := fun X Y x y => by
        rw [turn, if_pos hq]
        simp
      have hk : ∀ X Y : List D.L, (X ++ b :: a :: Y).filterMap (D.keepLeg b) =
          (X ++ a :: b :: Y).filterMap (D.keepLeg b) := fun X Y => by
        simp [keepLeg, hab]
      rw [ht] at hp₂
      rw [ht, ht, Int.sign_eq_neg_one_of_neg hq, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      exact (neg_sub _ _).symm.trans (congrArg Neg.neg ((of_setLegs_sub k D hab hp₂).trans
        (congrArg (fun l => of k _ ((D.fuse a b hab).setLegs () l)) (hk _ _).symm)))
    · exact (s a).elim0
    · have ht : ∀ l : List D.L, turn q l = l := fun l => if_neg hq.not_gt
      rw [ht] at hp₁
      rw [ht, ht, Int.sign_eq_one_of_pos hq, Int.cast_one, one_smul]
      exact of_setLegs_sub k D hab hp₁
  · rw [sheetWord_swap U V (a, s a) (b, s b) fun e => h e.symm, sub_self]
/-- The sum of the liftings respects the relation STU, up to the sign of `q`. -/
theorem sum_of_lift_stu (D : TangleDiagram Unit) (q : ℤ) {a b : D.L} (hab : a ≠ b)
    {l₁ l₂ : List D.L} (hl : D.legs () = l₁ ++ a :: b :: l₂) :
    ((q.sign : k) • ∑ s, of k _ (lift (D.fuse a b hab) q s) : ClosedSpace k) =
      ∑ s, of k _ (lift D q s) - ∑ s, of k _ (lift (D.permLegs (Equiv.swap a b)) q s) := by
  refine Eq.symm (Eq.trans (Finset.sum_sub_distrib _ _).symm ?_)
  rw [Finset.sum_congr rfl fun s _ => of_lift_sub k D q hab hl s, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.piSplitAt b fun _ => Fin q.natAbs) _
    (fun x : Fin q.natAbs × ({l : D.L // l ≠ b} → Fin q.natAbs) => if x.1 = x.2 ⟨a, hab⟩
      then (q.sign : k) • of k _ (lift (D.fuse a b hab) q x.2) else 0) fun s => rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (s ⟨a, hab⟩) fun _ =>
    (q.sign : k) • of k _ (lift (D.fuse a b hab) q s), if_pos (Finset.mem_univ _)]

/-- The sum of the liftings of a diagram, with the sign of `q` to the power of the number of the
trivalent vertices. -/
def signedSum (q : ℤ) (D : TangleDiagram Unit) : ClosedSpace k :=
  (q.sign : k) ^ Fintype.card D.V • ∑ s, of k _ (lift D q s)

theorem signedSum_iso (q : ℤ) {D E : TangleDiagram Unit}
    (h : Iso (fun _ => SiteKind.circle) D E) : signedSum k q E = signedSum k q D := by
  rw [signedSum, signedSum, sum_of_lift_iso k h]
  obtain ⟨f, -⟩ := h
  rw [Fintype.card_congr f]

theorem signedSum_swapSlots (q : ℤ) (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    signedSum k q (D.swapSlots v i j) = -signedSum k q D := by
  rw [signedSum, sum_of_lift_swapSlots k D q v hij, smul_neg]
  rfl

theorem signedSum_ihx (q : ℤ) (D : TangleDiagram Unit) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    signedSum k q D = signedSum k q (D.ihxSwap v w 1 hD (by decide)) +
      signedSum k q (D.ihxSwap v w 2 hD (by decide)) := by
  rw [signedSum, sum_of_lift_ihx k D q hD hvw, smul_add]
  rfl

theorem signedSum_stu (q : ℤ) (D : TangleDiagram Unit) {a b : D.L} (hab : a ≠ b)
    {l₁ l₂ : List D.L} (hl : D.legs () = l₁ ++ a :: b :: l₂) :
    signedSum k q (D.fuse a b hab) =
      signedSum k q D - signedSum k q (D.permLegs (Equiv.swap a b)) := by
  have hV : Fintype.card (D.fuse a b hab).V = Fintype.card D.V + 1 := Fintype.card_option
  rw [signedSum, hV, pow_succ, mul_smul, sum_of_lift_stu k D q hab hl, smul_sub]
  rfl

end Published2.Adams

end
