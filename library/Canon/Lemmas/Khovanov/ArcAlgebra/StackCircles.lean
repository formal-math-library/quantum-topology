import Canon.Khovanov.ArcAlgebra.Compose
import Canon.Lemmas.Khovanov.ArcAlgebra.PairingJoin

/-!
# The circles of stacked resolutions

The circles of a resolution of a stacked code, closed by matchings at the two outer lines, are the
classes of the points of the two codes under their arcs, their resolutions, the outer matchings and
the joins of the middle end points.

## Main definitions and results

* `KhovanovArc.endClosing`: the pairing of the darts by a resolution and two maps of the end points.
* `KhovanovArc.stackCircleEquiv`: the circles of the stack as those classes.
-/

open TangleB TemperleyLiebB
open TangleB.PD (loopsAfter loopsAfter_all)

namespace KhovanovArc

/-- The pairing of the darts by the resolution `s` and the maps `f` at the bottom and `g` at the
top end points. -/
def endClosing {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) (f : Fin (2 * n) → Fin (2 * n))
    (g : Fin (2 * m) → Fin (2 * m)) : D.Dart → D.Dart :=
  Sum.map (D.smooth s) (Sum.map f g)

variable {k m n : ℕ}

/-- A closed component without crossings is a circle of its own. -/
theorem eq_of_circleSetoid_inr {D : PD (2 * n) (2 * m)} {f : D.Dart → D.Dart}
    {l : Fin D.loops} {q : Point D} (h : circleSetoid D f (Sum.inr l) q) : q = Sum.inr l := by
  have key : ∀ p q, circleSetoid D f p q → (p = Sum.inr l ↔ q = Sum.inr l) := fun p q h => by
    induction h with
    | rel p q h => rcases p with x | x <;> rcases q with y | y <;> first | exact h.elim | simp
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ h).1 rfl

/-- A dart lies on no closed component without crossings. -/
theorem not_circleSetoid_inl_inr {D : PD (2 * n) (2 * m)} {f : D.Dart → D.Dart} (x : D.Dart)
    (l : Fin D.loops) : ¬circleSetoid D f (Sum.inl x) (Sum.inr l) := fun h =>
  Sum.inl_ne_inr (eq_of_circleSetoid_inr (Setoid.symm' _ h))

variable (D₂ : PD (2 * m) (2 * k)) (D₁ : PD (2 * n) (2 * m))

/-- The pairs of middle end points, in their order. -/
def middlePairs : List ((D₁.Dart ⊕ D₂.Dart) × (D₁.Dart ⊕ D₂.Dart)) :=
  (List.finRange (2 * m)).map fun j =>
    (Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j)))

/-- The two components of the surface over the open middle line: the outer matchings and the
middle joins. -/
abbrev openSetoid (s₂ : D₂.State) (s₁ : D₁.State) (c : Matching n) (e : Matching k) :
    Setoid (PairPoint D₂ D₁) :=
  pairSetoid D₂ D₁ (endClosing D₂ s₂ id e.partner) (endClosing D₁ s₁ c.partner id)

variable {D₂ D₁}

/-- The middle end points. -/
theorem pairPoints_middlePairs :
    pairPoints (middlePairs D₂ D₁) = PD.middlePoints D₂ D₁ :=
  PD.pairPoints_middle D₂ D₁

/-- The middle end points are joined one pair at a time. -/
theorem joinable_middlePairs : Joinable (∅ : Set (D₁.Dart ⊕ D₂.Dart)) (middlePairs D₂ D₁) :=
  PD.joinable_middle D₂ D₁ _ (List.nodup_finRange _) ∅ fun _ _ => ⟨id, id⟩

/-- The place of a dart of the stack in the two codes determines it. -/
theorem stackIncl_injective : Function.Injective (PD.stackIncl D₂ D₁) := fun x y h => by
  rw [← PD.stackProj_stackIncl D₂ D₁ x x, h, PD.stackProj_stackIncl]

/-- Away from the middle line every dart of the two codes is a dart of the stack. -/
theorem exists_stackIncl_of_notMem {w : D₁.Dart ⊕ D₂.Dart} (hw : w ∉ PD.middlePoints D₂ D₁) :
    ∃ x, PD.stackIncl D₂ D₁ x = w := by
  rcases w with (x | i | j) | (x | i | j)
  · exact ⟨Sum.inl (Fin.natAdd _ x.1, x.2), PD.stackIncl_natAdd D₂ D₁ x.1 x.2⟩
  · exact ⟨Sum.inr (Sum.inl i), rfl⟩
  · exact absurd ⟨j, Or.inl rfl⟩ hw
  · exact ⟨Sum.inl (Fin.castAdd _ x.1, x.2), PD.stackIncl_castAdd D₂ D₁ x.1 x.2⟩
  · exact absurd ⟨i, Or.inr rfl⟩ hw
  · exact ⟨Sum.inr (Sum.inr j), rfl⟩

variable {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} {c : Matching n}
  {e : Matching k}

/-- A step of the outer pairings, away from the middle line. -/
def outerStep (s₂ : D₂.State) (s₁ : D₁.State) (c : Matching n) (e : Matching k)
    (u v : D₁.Dart ⊕ D₂.Dart) : Prop :=
  Sum.map (endClosing D₁ s₁ c.partner id) (endClosing D₂ s₂ id e.partner) u = v ∧
    u ∉ PD.middlePoints D₂ D₁

/-- An outer step leads away from the middle line. -/
theorem notMem_of_outerStep {u v : D₁.Dart ⊕ D₂.Dart} (h : outerStep s₂ s₁ c e u v) :
    u ∉ PD.middlePoints D₂ D₁ ∧ v ∉ PD.middlePoints D₂ D₁ := by
  refine ⟨h.2, h.1 ▸ ?_⟩
  have hu := h.2
  rcases u with (x | i | j) | (x | i | j) <;>
    simp [PD.middlePoints, endClosing] at hu ⊢

/-- The joins of the middle line. -/
theorem mem_middlePairs {u v : D₁.Dart ⊕ D₂.Dart} :
    (u, v) ∈ middlePairs D₂ D₁ ↔
      ∃ j, u = Sum.inl (Sum.inr (Sum.inr j)) ∧ v = Sum.inr (Sum.inr (Sum.inl j)) := by
  simp [middlePairs, eq_comm]

/-- Components of the open middle line, on darts. -/
theorem openSetoid_dartPoint_iff (u v : D₁.Dart ⊕ D₂.Dart) :
    openSetoid D₂ D₁ s₂ s₁ c e (dartPoint D₂ D₁ u) (dartPoint D₂ D₁ v) ↔
      JoinRel (Sum.map D₁.edge D₂.edge) (outerStep s₂ s₁ c e) (middlePairs D₂ D₁) u v := by
  constructor
  · intro h
    let J := JoinRel (Sum.map D₁.edge D₂.edge) (outerStep s₂ s₁ c e) (middlePairs D₂ D₁)
    have step : ∀ u : D₁.Dart ⊕ D₂.Dart,
        J u (Sum.map (endClosing D₁ s₁ c.partner id) (endClosing D₂ s₂ id e.partner) u) := by
      intro u
      by_cases hu : u ∈ PD.middlePoints D₂ D₁
      · obtain ⟨j, rfl | rfl⟩ := hu <;> exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (.inr (.inl ⟨rfl, hu⟩))
    have key : ∀ p q, openSetoid D₂ D₁ s₂ s₁ c e p q → p = q ∨
        ∃ u v, p = dartPoint D₂ D₁ u ∧ q = dartPoint D₂ D₁ v ∧ J u v := by
      intro p q h
      induction h with
      | rel p q h =>
        rcases p with p | p <;> rcases q with q | q
        · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
          refine .inr ⟨Sum.inl x, Sum.inl y, rfl, rfl, ?_⟩
          rcases h with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (.inl rfl)
          · exact step (Sum.inl x)
        · obtain ⟨j, rfl, rfl⟩ := h
          exact .inr ⟨_, _, rfl, rfl,
            Relation.EqvGen.rel _ _ (.inr (.inr (mem_middlePairs.2 ⟨j, rfl, rfl⟩)))⟩
        · exact h.elim
        · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
          refine .inr ⟨Sum.inr x, Sum.inr y, rfl, rfl, ?_⟩
          rcases h with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (.inl rfl)
          · exact step (Sum.inr x)
      | refl p => exact .inl rfl
      | symm p q _ ih =>
        rcases ih with rfl | ⟨u, v, h₁, h₂, h⟩
        · exact .inl rfl
        · exact .inr ⟨v, u, h₂, h₁, h.symm⟩
      | trans p q r _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨u, v, h₁, h₂, h⟩
        · exact ih₂
        rcases ih₂ with rfl | ⟨u', v', h₁', h₂', h'⟩
        · exact .inr ⟨u, v, h₁, h₂, h⟩
        obtain rfl := Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩
          (h₂.symm.trans h₁')
        exact .inr ⟨u, v', h₁, h₂', h.trans _ _ _ h'⟩
    have inj : Function.Injective (dartPoint D₂ D₁) :=
      Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩
    rcases key _ _ h with h | ⟨u', v', h₁, h₂, h⟩
    · obtain rfl := inj h
      exact .refl _
    · obtain rfl := inj h₁
      obtain rfl := inj h₂
      exact h
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | ⟨rfl, -⟩ | h
      · rcases a with a | a <;> exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases a with a | a <;> exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · obtain ⟨j, rfl, rfl⟩ := mem_middlePairs.1 h
        exact Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- The closing of the stack, in the two codes. -/
theorem stackIncl_closing (hs : s = Fin.append s₂ s₁) (x : (D₂.stack D₁).Dart) :
    Sum.map (endClosing D₁ s₁ c.partner id) (endClosing D₂ s₂ id e.partner)
        (PD.stackIncl D₂ D₁ x) =
      PD.stackIncl D₂ D₁ (closing (D₂.stack D₁) s c e x) := by
  subst hs
  rcases x with ⟨l, i⟩ | i | j
  · induction l using Fin.addCases with
    | left l =>
      exact (congrArg (Sum.map _ _) (PD.stackIncl_castAdd D₂ D₁ l i)).trans
        (stackIncl_smooth_castAdd s₂ s₁ l i).symm
    | right r =>
      exact (congrArg (Sum.map _ _) (PD.stackIncl_natAdd D₂ D₁ r i)).trans
        (stackIncl_smooth_natAdd s₂ s₁ r i).symm
  · rfl
  · rfl

/-- The circles of the stack through darts. -/
theorem openSetoid_stackPoint_inl_iff (hs : s = Fin.append s₂ s₁)
    (x y : (D₂.stack D₁).Dart) :
    openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ (Sum.inl x)) (stackPoint D₂ D₁ (Sum.inl y)) ↔
      Quotient.mk (circleSetoid (D₂.stack D₁) (closing (D₂.stack D₁) s c e)) (Sum.inl x) =
        Quotient.mk _ (Sum.inl y) := by
  refine (openSetoid_dartPoint_iff (PD.stackIncl D₂ D₁ x) (PD.stackIncl D₂ D₁ y)).trans ?_
  rw [joinRel_iff (R := outerStep s₂ s₁ c e) (middlePairs D₂ D₁) (Sum.map D₁.edge D₂.edge)
    (D₂.loops + D₁.loops) ∅ (PD.isPairing_map_edge D₂ D₁) joinable_middlePairs
    (fun u v h => by rw [pairPoints_middlePairs]; exact notMem_of_outerStep h)
    (by rw [pairPoints_middlePairs]; exact PD.stackIncl_notMem D₂ D₁ x)
    (by rw [pairPoints_middlePairs]; exact PD.stackIncl_notMem D₂ D₁ y)]
  have hedge : ∀ z : (D₂.stack D₁).Dart, PD.stackIncl D₂ D₁ ((D₂.stack D₁).edge z) =
      (PD.stackJoin D₂ D₁).1 (PD.stackIncl D₂ D₁ z) := PD.stackIncl_stackEdge D₂ D₁
  change JoinRel (PD.stackJoin D₂ D₁).1 _ [] _ _ ↔ _
  constructor
  · intro h
    let h' : D₁.Dart ⊕ D₂.Dart → Option (Circle (D₂.stack D₁) s c e) := fun w =>
      if hw : ∃ z, PD.stackIncl D₂ D₁ z = w then some (Quotient.mk _ (Sum.inl hw.choose)) else none
    have hsome : ∀ z, h' (PD.stackIncl D₂ D₁ z) = some (Quotient.mk _ (Sum.inl z)) := fun z => by
      have hw : ∃ z', PD.stackIncl D₂ D₁ z' = PD.stackIncl D₂ D₁ z := ⟨z, rfl⟩
      simp only [h', dif_pos hw]
      exact congrArg (fun z => some (Quotient.mk _ (Sum.inl z)))
        (stackIncl_injective hw.choose_spec)
    have hw : ∀ w, w ∉ PD.middlePoints D₂ D₁ → ∃ z, PD.stackIncl D₂ D₁ z = w :=
      fun w hw => ⟨_, PD.stackIncl_stackProj D₂ D₁ x hw⟩
    have key : ∀ a b, JoinRel (PD.stackJoin D₂ D₁).1 (outerStep s₂ s₁ c e) [] a b →
        h' a = h' b := fun a b h => by
      induction h with
      | rel a b h =>
        rcases h with rfl | h | h
        · by_cases ha : a ∈ PD.middlePoints D₂ D₁
          · rw [((PD.isPairing_stackJoin D₂ D₁).2 a).2 ha]
          · obtain ⟨z, rfl⟩ := hw a ha
            exact (hsome z).trans ((congrArg some (Quotient.sound (Relation.EqvGen.rel
              (Sum.inl z) (Sum.inl ((D₂.stack D₁).edge z)) (Or.inl rfl)))).trans
                ((congrArg h' (hedge z)).symm.trans (hsome _)).symm)
        · obtain ⟨z, rfl⟩ := hw a h.2
          exact (hsome z).trans ((congrArg some (Quotient.sound (Relation.EqvGen.rel
            (Sum.inl z) (Sum.inl (closing (D₂.stack D₁) s c e z)) (Or.inr rfl)))).trans
              ((congrArg h' (h.1.symm.trans (stackIncl_closing hs z))).trans (hsome _)).symm)
        · exact absurd h List.not_mem_nil
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact Option.some_injective _ ((hsome x).symm.trans ((key _ _ h).trans (hsome y)))
  · intro h
    have key : ∀ p q, circleSetoid (D₂.stack D₁) (closing (D₂.stack D₁) s c e) p q → p = q ∨
        ∃ x y, p = Sum.inl x ∧ q = Sum.inl y ∧
          JoinRel (PD.stackJoin D₂ D₁).1 (outerStep s₂ s₁ c e) [] (PD.stackIncl D₂ D₁ x)
            (PD.stackIncl D₂ D₁ y) := fun p q h => by
      induction h with
      | rel p q h =>
        rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
        refine .inr ⟨x, y, rfl, rfl, Relation.EqvGen.rel _ _ ?_⟩
        rcases h with rfl | rfl
        · exact .inl (hedge x).symm
        · exact .inr (.inl ⟨stackIncl_closing hs x, PD.stackIncl_notMem D₂ D₁ x⟩)
      | refl p => exact .inl rfl
      | symm p q _ ih =>
        rcases ih with rfl | ⟨x, y, hp, hq, h⟩
        · exact .inl rfl
        · exact .inr ⟨y, x, hq, hp, h.symm⟩
      | trans p q r _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨x, y, hp, hq, h⟩
        · exact ih₂
        rcases ih₂ with rfl | ⟨x', y', hp', hq', h'⟩
        · exact .inr ⟨x, y, hp, hq, h⟩
        obtain rfl := Sum.inl_injective (hq.symm.trans hp')
        exact .inr ⟨x, y', hp, hq', h.trans _ _ _ h'⟩
    rcases key _ _ (Quotient.exact h) with h | ⟨x', y', hx, hy, h⟩
    · obtain rfl := Sum.inl_injective h
      exact .refl _
    · obtain rfl := Sum.inl_injective hx
      obtain rfl := Sum.inl_injective hy
      exact h

/-- The number of closed curves grows along the middle line. -/
theorem loopsAfter_mono : Monotone (loopsAfter D₂ D₁) := by
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases h : i < (middlePairs D₂ D₁).length
  · exact le_of_le_of_eq (Nat.le_add_right _ _)
      (count_take_succ (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) _ h).symm
  · have hlen : ∀ j, i ≤ j → (middlePairs D₂ D₁).take j = middlePairs D₂ D₁ := fun j hj =>
      List.take_of_length_le ((not_lt.1 h).trans hj)
    exact le_of_eq (congrArg
      (fun L => (List.foldl joinStep (Sum.map D₁.edge D₂.edge, D₂.loops + D₁.loops) L).2)
      ((hlen i le_rfl).trans (hlen (i + 1) (Nat.le_succ i)).symm))

/-- A pair that closes up a curve adds one. -/
theorem loopsAfter_of_closes {i : ℕ} {z : D₁.Dart ⊕ D₂.Dart}
    (h : Closes (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) (middlePairs D₂ D₁) i z) :
    loopsAfter D₂ D₁ (i + 1) = loopsAfter D₂ D₁ i + 1 := by
  obtain ⟨hi, hc, -⟩ := h
  exact (count_take_succ _ _ _ hi).trans (congrArg _ (if_pos hc))

/-- The pair of a middle index. -/
theorem fst_middlePairs {i : ℕ} (hi : i < (middlePairs D₂ D₁).length) :
    ((middlePairs D₂ D₁)[i]).1 =
      Sum.inl (Sum.inr (Sum.inr ⟨i, by simpa [middlePairs] using hi⟩)) := by
  simp [middlePairs]

/-- The point of a new closed component is the left end of the join that closes it. -/
theorem exists_closes_loopPoint (l : Fin (D₂.stack D₁).loops)
    (h : D₂.loops + D₁.loops ≤ l.1) :
    ∃ i z, Closes (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) (middlePairs D₂ D₁) i z ∧
      loopsAfter D₂ D₁ i = l.1 ∧ loopPoint D₂ D₁ l = dartPoint D₂ D₁ z := by
  have hex : ∃ j, l.1 < loopsAfter D₂ D₁ j := ⟨2 * m, by rw [loopsAfter_all]; exact l.2⟩
  have h0 : Nat.find hex ≠ 0 := fun e => by
    have h1 := Nat.find_spec hex
    rw [e] at h1
    exact absurd h1 (not_lt.2 h)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hle : i + 1 ≤ 2 * m := by
    have : Nat.find hex ≤ 2 * m := Nat.find_min' hex (by rw [loopsAfter_all]; exact l.2)
    omega
  have hspec : l.1 < loopsAfter D₂ D₁ (i + 1) := by
    have := Nat.find_spec hex
    rwa [hi] at this
  have hmin : loopsAfter D₂ D₁ i ≤ l.1 := not_lt.1 (Nat.find_min hex (by omega))
  have hil : i < (middlePairs D₂ D₁).length := by simp [middlePairs]; omega
  have hstep : loopsAfter D₂ D₁ (i + 1) = loopsAfter D₂ D₁ i +
      (if (((middlePairs D₂ D₁).take i).foldl joinStep
          (Sum.map D₁.edge D₂.edge, D₂.loops + D₁.loops)).1 ((middlePairs D₂ D₁)[i]).1 =
        ((middlePairs D₂ D₁)[i]).2 then 1 else 0) :=
    count_take_succ _ _ _ hil
  refine ⟨i, _, ⟨hil, ?_, rfl⟩, ?_, ?_⟩
  · by_contra hne
    rw [if_neg hne] at hstep
    omega
  · split_ifs at hstep <;> omega
  · rw [loopPoint, dif_neg (by omega), dif_neg (by omega), PD.closingJoin, fst_middlePairs]
    exact congrArg (fun j => dartPoint D₂ D₁ (Sum.inl (Sum.inr (Sum.inr j))))
      (Fin.ext (by simp only; omega))

/-- Every join that closes up a curve gives a closed component. -/
theorem exists_loopPoint_of_closes {i : ℕ} {z : D₁.Dart ⊕ D₂.Dart}
    (h : Closes (Sum.map D₁.edge D₂.edge) (D₂.loops + D₁.loops) (middlePairs D₂ D₁) i z) :
    ∃ l : Fin (D₂.stack D₁).loops, D₂.loops + D₁.loops ≤ l.1 ∧
      loopPoint D₂ D₁ l = dartPoint D₂ D₁ z := by
  have hi : i + 1 ≤ 2 * m := by
    have := h.1
    simp [middlePairs] at this
    omega
  have hlt : loopsAfter D₂ D₁ i < (D₂.stack D₁).loops := by
    rw [← loopsAfter_all]
    have := loopsAfter_mono (D₂ := D₂) (D₁ := D₁) hi
    rw [loopsAfter_of_closes h] at this
    omega
  have h0 : D₂.loops + D₁.loops ≤ loopsAfter D₂ D₁ i :=
    le_of_eq_of_le (show D₂.loops + D₁.loops = loopsAfter D₂ D₁ 0 from rfl)
      (loopsAfter_mono (Nat.zero_le i))
  obtain ⟨i', z', h', hl, hz⟩ := exists_closes_loopPoint ⟨_, hlt⟩ h0
  refine ⟨_, h0, hz.trans (congrArg _ ?_)⟩
  have hii : i' = i := by
    rcases lt_trichotomy i' i with hlt' | rfl | hlt'
    · have := loopsAfter_mono (D₂ := D₂) (D₁ := D₁) (Nat.succ_le_iff.2 hlt')
      simp only [Nat.succ_eq_add_one, loopsAfter_of_closes h'] at this hl
      omega
    · rfl
    · have := loopsAfter_mono (D₂ := D₂) (D₁ := D₁) (Nat.succ_le_iff.2 hlt')
      simp only [Nat.succ_eq_add_one, loopsAfter_of_closes h] at this hl
      omega
  subst hii
  obtain ⟨_, -, rfl⟩ := h
  obtain ⟨_, -, rfl⟩ := h'
  rfl

/-- A closed component of one of the codes is a class of its own. -/
theorem eq_of_openSetoid_loop {p q : PairPoint D₂ D₁} (h : openSetoid D₂ D₁ s₂ s₁ c e p q) :
    (∃ u v, p = dartPoint D₂ D₁ u ∧ q = dartPoint D₂ D₁ v) ∨ p = q := by
  induction h with
  | rel p q h =>
    rcases p with p | p <;> rcases q with q | q
    · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      exact .inl ⟨Sum.inl x, Sum.inl y, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := h
      exact .inl ⟨Sum.inl _, Sum.inr _, rfl, rfl⟩
    · exact h.elim
    · rcases p with x | l <;> rcases q with y | l' <;> try exact h.elim
      exact .inl ⟨Sum.inr x, Sum.inr y, rfl, rfl⟩
  | refl => exact .inr rfl
  | symm p q _ ih => exact ih.imp (fun ⟨u, v, hu, hv⟩ => ⟨v, u, hv, hu⟩) Eq.symm
  | trans p q r _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u, v, hu, hv⟩ | rfl
    · rcases ih₂ with ⟨u', v', -, hv'⟩ | rfl
      · exact .inl ⟨u, v', hu, hv'⟩
      · exact .inl ⟨u, v, hu, hv⟩
    · exact ih₂

/-- **The circles of the stack are the classes of its points in the two codes.** -/
theorem openSetoid_stackPoint_iff (hs : s = Fin.append s₂ s₁) (p q : Point (D₂.stack D₁)) :
    openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ p) (stackPoint D₂ D₁ q) ↔
      Quotient.mk (circleSetoid (D₂.stack D₁) (closing (D₂.stack D₁) s c e)) p =
        Quotient.mk _ q := by
  have hR : ∀ u v, outerStep s₂ s₁ c e u v →
      u ∉ pairPoints (middlePairs D₂ D₁) ∧ v ∉ pairPoints (middlePairs D₂ D₁) := fun u v h => by
    rw [pairPoints_middlePairs]; exact notMem_of_outerStep h
  -- the loops
  have hold : ∀ l : Fin (D₂.stack D₁).loops, l.1 < D₂.loops + D₁.loops →
      ∀ u, loopPoint D₂ D₁ l ≠ dartPoint D₂ D₁ u := fun l hl u e => by
    unfold loopPoint at e
    split_ifs at e <;> rcases u with u | u <;> simp [dartPoint] at e
  have hdart : ∀ x (l : Fin (D₂.stack D₁).loops),
      ¬openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ (Sum.inl x))
        (stackPoint D₂ D₁ (Sum.inr l)) := by
    intro x l h
    by_cases hl : l.1 < D₂.loops + D₁.loops
    · rcases eq_of_openSetoid_loop h with ⟨u, v, -, hv⟩ | e
      · exact hold l hl v hv
      · exact hold l hl _ e.symm
    · obtain ⟨i, z, hc, -, hz⟩ := exists_closes_loopPoint l (not_lt.1 hl)
      refine not_joinRel_closes _ _ _ ∅ (PD.isPairing_map_edge D₂ D₁) joinable_middlePairs hR i z
        (PD.stackIncl D₂ D₁ x) hc
        (by rw [pairPoints_middlePairs]; exact PD.stackIncl_notMem D₂ D₁ x)
        ((openSetoid_dartPoint_iff _ _).1 ?_).symm
      exact hz ▸ h
  have hloop : ∀ l l' : Fin (D₂.stack D₁).loops,
      openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ (Sum.inr l)) (stackPoint D₂ D₁ (Sum.inr l')) →
        l = l' := by
    intro l l' h
    change openSetoid D₂ D₁ s₂ s₁ c e (loopPoint D₂ D₁ l) (loopPoint D₂ D₁ l') at h
    by_cases hl : l.1 < D₂.loops + D₁.loops
    · rcases eq_of_openSetoid_loop h with ⟨u, -, hu, -⟩ | h
      · exact absurd hu (hold l hl u)
      · by_cases hl' : l'.1 < D₂.loops + D₁.loops
        · unfold loopPoint at h
          split_ifs at h <;> simp at h <;> exact Fin.ext (by omega)
        · obtain ⟨i, z, -, -, hz⟩ := exists_closes_loopPoint l' (not_lt.1 hl')
          exact absurd (h.trans hz) (hold l hl z)
    · obtain ⟨i, z, hc, hi, hz⟩ := exists_closes_loopPoint l (not_lt.1 hl)
      by_cases hl' : l'.1 < D₂.loops + D₁.loops
      · rcases eq_of_openSetoid_loop h with ⟨-, v, -, hv⟩ | h
        · exact absurd hv (hold l' hl' v)
        · exact absurd (h.symm.trans hz) (hold l' hl' z)
      · obtain ⟨i', z', hc', hi', hz'⟩ := exists_closes_loopPoint l' (not_lt.1 hl')
        rw [hz, hz'] at h
        have := eq_of_joinRel_closes _ _ _ ∅ (PD.isPairing_map_edge D₂ D₁) joinable_middlePairs hR
          i i' z z' hc hc' ((openSetoid_dartPoint_iff _ _).1 h)
        subst this
        exact Fin.ext (hi.symm.trans hi')
  rcases p with x | l <;> rcases q with y | l'
  · exact openSetoid_stackPoint_inl_iff hs x y
  · refine ⟨fun h => absurd h (hdart x l'), fun h => ?_⟩
    exact absurd (Quotient.exact h) (not_circleSetoid_inl_inr x l')
  · refine ⟨fun h => absurd (Setoid.symm' _ h) (hdart y l), fun h => ?_⟩
    exact absurd (Quotient.exact h.symm) (not_circleSetoid_inl_inr y l)
  · refine ⟨fun h => by rw [hloop l l' h], fun h => ?_⟩
    rw [eq_of_circleSetoid_inr (Quotient.exact h)]

/-- Every class meets a point of the stack. -/
theorem exists_openSetoid_stackPoint (w : PairPoint D₂ D₁) :
    ∃ p, openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ p) w := by
  have hcast : D₂.loops + D₁.loops ≤ (D₂.stack D₁).loops := by
    rw [← loopsAfter_all]
    exact le_of_eq_of_le (show D₂.loops + D₁.loops = loopsAfter D₂ D₁ 0 from rfl)
      (loopsAfter_mono (Nat.zero_le _))
  have key : ∀ u, ∃ p, openSetoid D₂ D₁ s₂ s₁ c e (stackPoint D₂ D₁ p) (dartPoint D₂ D₁ u) := by
    intro u
    rcases exists_joinRel_outside (R := outerStep s₂ s₁ c e) (middlePairs D₂ D₁) _
        (D₂.loops + D₁.loops) ∅ (PD.isPairing_map_edge D₂ D₁) joinable_middlePairs
        (fun u v h => by rw [pairPoints_middlePairs]; exact notMem_of_outerStep h) u
        (Set.notMem_empty u) with ⟨a, -, ha, h⟩ | ⟨i, z, hc, h⟩
    · rw [pairPoints_middlePairs] at ha
      obtain ⟨x, hx⟩ : ∃ x, PD.stackIncl D₂ D₁ x = a :=
        exists_stackIncl_of_notMem ha
      exact ⟨Sum.inl x, (openSetoid_dartPoint_iff _ _).2 (hx.symm ▸ h.symm)⟩
    · obtain ⟨l, -, hz⟩ := exists_loopPoint_of_closes hc
      refine ⟨Sum.inr l, ?_⟩
      change openSetoid D₂ D₁ s₂ s₁ c e (loopPoint D₂ D₁ l) _
      rw [hz]
      exact (openSetoid_dartPoint_iff _ _).2 h.symm
  rcases w with (x | l) | (x | l)
  · exact key (Sum.inl x)
  · refine ⟨Sum.inr ⟨D₂.loops + l.1, by omega⟩, ?_⟩
    change openSetoid D₂ D₁ s₂ s₁ c e (loopPoint D₂ D₁ _) _
    rw [loopPoint, dif_neg (by simp), dif_pos (by simp)]
    exact (congrArg (openSetoid D₂ D₁ s₂ s₁ c e · _) (congrArg (Sum.inl ∘ Sum.inr)
      (Fin.ext (Nat.add_sub_cancel_left _ _)))).mpr (Setoid.refl' _ _)
  · exact key (Sum.inr x)
  · refine ⟨Sum.inr ⟨l.1, by omega⟩, ?_⟩
    change openSetoid D₂ D₁ s₂ s₁ c e (loopPoint D₂ D₁ _) _
    rw [loopPoint, dif_pos l.2]

/-- The circles of the stack as classes of the points of the two codes. -/
noncomputable def stackCircleEquiv (hs : s = Fin.append s₂ s₁) :
    Circle (D₂.stack D₁) s c e ≃ Quotient (openSetoid D₂ D₁ s₂ s₁ c e) :=
  Equiv.ofBijective
    (Quotient.map (stackPoint D₂ D₁) fun p q h =>
      (openSetoid_stackPoint_iff hs p q).2 (Quotient.sound h))
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q h =>
      (openSetoid_stackPoint_iff hs p q).1 (Quotient.exact h),
    fun w => Quotient.inductionOn w fun w => by
      obtain ⟨p, hp⟩ := exists_openSetoid_stackPoint w
      exact ⟨Quotient.mk _ p, Quotient.sound hp⟩⟩

/-- The class of a point of the stack. -/
@[simp]
theorem stackCircleEquiv_mk (hs : s = Fin.append s₂ s₁) (p : Point (D₂.stack D₁)) :
    stackCircleEquiv (c := c) (e := e) hs (Quotient.mk _ p) =
      Quotient.mk _ (stackPoint D₂ D₁ p) :=
  rfl

end KhovanovArc
