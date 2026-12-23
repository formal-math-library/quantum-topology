/-
The check of a Lee cycle at a state, term by term.
-/
import Canon.Lemmas.Lee.CycleCertificate

/-!
# Checking a cycle at a state term by term

`KhovanovB.ClosedAt` runs through all labellings of a state.  An edge sends a term only to the
labellings that agree with it away from the crossing, at most four of them, so it is enough to
list these contributions and to split the list by the bits of the labellings.

* `KhovanovB.SparseClosedAt`: the check.
* `KhovanovB.SparseClosedAt.closedAt`: it gives `KhovanovB.ClosedAt`.
-/

namespace KhovanovB

open CircleTable

/-- The circles of the first table that are away from the crossing `c`. -/
def awayCircles (T : CircleTable) (c : ℕ) : List ℕ :=
  (List.range T.num).filter fun j => decide (j ≠ T.id (4 * c) ∧ j ≠ T.id (4 * c + 2))

/-- The bits of a labelling of the second table that are fixed by a labelling `L` of the first,
for the circles in a list. -/
def forcedBits (T T' : CircleTable) (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: l => (if L.testBit j then 2 ^ T'.id (T.rep j) else 0) ||| forcedBits T T' L l

/-- The labellings of the second table that an edge may give to a term. -/
def edgeTargets (T T' : CircleTable) (c L : ℕ) : List ℕ :=
  ([0, 2 ^ T'.id (4 * c), 2 ^ T'.id (4 * c + 2),
      2 ^ T'.id (4 * c) ||| 2 ^ T'.id (4 * c + 2)].map
    (forcedBits T T' L (awayCircles T c) ||| ·)).dedup

/-- Every circle of the second table comes from one away from the crossing or passes the
crossing. -/
def CoversAfter (T T' : CircleTable) (c : ℕ) : Prop :=
  ∀ i < T'.num, i = T'.id (4 * c) ∨ i = T'.id (4 * c + 2) ∨
    ∃ j ∈ awayCircles T c, T'.id (T.rep j) = i

instance (T T' : CircleTable) (c : ℕ) : Decidable (CoversAfter T T' c) :=
  inferInstanceAs (Decidable (∀ i < _, _))

/-- The contributions of an edge, as pairs of a labelling and a coefficient. -/
def edgeTerms (T' : CircleTable) (e : ℕ × ChainGroup) : List (ℕ × ℤ) :=
  e.2.2.flatMap fun p => (edgeTargets e.2.1 T' e.1 p.1).map fun L' =>
    (L', edgeSignNum e.2.1.bits e.1 * (p.2 * edgeCoeff e.2.1 T' e.1 p.1 L'))

/-- Whether the coefficients of a list cancel in every class of labellings with the same last `n`
bits. -/
def cancelsBelow : ℕ → List (ℕ × ℤ) → Bool
  | 0, l => decide ((l.map Prod.snd).sum = 0)
  | n + 1, l => cancelsBelow n (l.filter fun p => !p.1.testBit n) &&
      cancelsBelow n (l.filter fun p => p.1.testBit n)

/-- The check at one state, term by term. -/
def SparseClosedAt (n : ℕ) (S : List ChainGroup) (T' : CircleTable) : Prop :=
  (∀ e ∈ edgesInto n T' S, Agree n e.2.1 T' e.1 ∧ CoversAfter e.2.1 T' e.1) ∧
    (∀ p ∈ (edgesInto n T' S).flatMap (edgeTerms T'), p.1 < 2 ^ T'.num) ∧
      cancelsBelow T'.num ((edgesInto n T' S).flatMap (edgeTerms T')) = true

instance (n : ℕ) (S : List ChainGroup) (T' : CircleTable) : Decidable (SparseClosedAt n S T') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- In a cancelling list the coefficients of each class cancel. -/
theorem sum_eq_zero_of_cancelsBelow : ∀ {n : ℕ} {l : List (ℕ × ℤ)}, cancelsBelow n l = true →
    ∀ K, ((l.filter fun p => decide (p.1 % 2 ^ n = K % 2 ^ n)).map Prod.snd).sum = 0
  | 0, l, h, K => by
    simpa [cancelsBelow, Nat.mod_one] using h
  | n + 1, l, h, K => by
    simp only [cancelsBelow, Bool.and_eq_true] at h
    have key : ∀ p : ℕ, (p % 2 ^ (n + 1) = K % 2 ^ (n + 1)) ↔
        p.testBit n = K.testBit n ∧ p % 2 ^ n = K % 2 ^ n := by
      intro p
      constructor
      · intro e
        constructor
        · simpa using congrArg (fun x => x.testBit n) e
        · have h2 := congrArg (fun x => x % 2 ^ n) e
          simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 n.le_succ)] at h2
          exact h2
      · rintro ⟨e1, e2⟩
        refine Nat.eq_of_testBit_eq fun i => ?_
        have e2' := congrArg (fun x => x.testBit i) e2
        simp only [Nat.testBit_mod_two_pow] at e2' ⊢
        rcases lt_trichotomy i n with hi | rfl | hi
        · simpa [hi, hi.trans n.lt_succ_self] using e2'
        · simp [e1]
        · simp [show ¬ i < n + 1 by omega]
    cases hK : K.testBit n
    · refine Eq.trans ?_ (sum_eq_zero_of_cancelsBelow h.1 K)
      rw [List.filter_filter]
      congr 2
      refine List.filter_congr fun p _ => ?_
      simp [key, hK, Bool.and_comm]
    · refine Eq.trans ?_ (sum_eq_zero_of_cancelsBelow h.2 K)
      rw [List.filter_filter]
      congr 2
      refine List.filter_congr fun p _ => ?_
      simp [key, hK, Bool.and_comm]

/-- A sum over a list without repetitions that picks out one value. -/
theorem sum_map_ite_eq {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α)
    (f : α → ℤ) : (l.map fun x => if x = a then f x else 0).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2]
    rcases eq_or_ne b a with rfl | hb
    · simp [hl.1]
    · simp [hb, Ne.symm hb]

/-- The bits forced by a labelling. -/
theorem testBit_forcedBits (T T' : CircleTable) (L : ℕ) (l : List ℕ) (i : ℕ) :
    (forcedBits T T' L l).testBit i = true ↔
      ∃ j ∈ l, L.testBit j = true ∧ T'.id (T.rep j) = i := by
  induction l with
  | nil => simp [forcedBits]
  | cons b l ih =>
    rw [forcedBits, Nat.testBit_or, Bool.or_eq_true, ih]
    cases h : L.testBit b <;> simp [h, Nat.testBit_two_pow]

/-- A labelling that an edge gives to a term with nonzero coefficient is listed. -/
theorem mem_edgeTargets {T T' : CircleTable} {c L L' : ℕ} (hL' : L' < 2 ^ T'.num)
    (hcov : CoversAfter T T' c) (hne : edgeCoeff T T' c L L' ≠ 0) :
    L' ∈ edgeTargets T T' c L := by
  unfold edgeCoeff at hne
  rw [ite_ne_right_iff] at hne
  obtain ⟨hag, -⟩ := hne
  set a := T'.id (4 * c) with ha
  set b := T'.id (4 * c + 2) with hb
  set m := forcedBits T T' L (awayCircles T c) with hm
  refine List.mem_dedup.2 (List.mem_map.2
    ⟨(if L'.testBit a then 2 ^ a else 0) ||| (if L'.testBit b then 2 ^ b else 0), ?_, ?_⟩)
  · rcases L'.testBit a <;> rcases L'.testBit b <;> simp [← ha, ← hb]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_or, ← hm, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true]
  have hforced : m.testBit i = true → L'.testBit i = true := by
    intro h
    obtain ⟨j, hj, hjL, rfl⟩ := (testBit_forcedBits T T' L _ i).1 h
    simp only [awayCircles, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
    rw [hag j hj.1 hj.2.1 hj.2.2]
    exact hjL
  constructor
  · rintro (h | h | h)
    · exact hforced h
    · split at h
      · next hLa =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact h ▸ hLa
      · simp at h
    · split at h
      · next hLb =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact h ▸ hLb
      · simp at h
  · intro h
    have hi : i < T'.num := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (hL'.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hc)))] at h
      exact Bool.false_ne_true h
    rcases hcov i hi with rfl | rfl | ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl (by simp [← ha] at h ⊢; simp [h]))
    · exact Or.inr (Or.inr (by simp [← hb] at h ⊢; simp [h]))
    · refine Or.inl ((testBit_forcedBits T T' L _ _).2 ⟨j, hj, ?_, rfl⟩)
      simp only [awayCircles, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      rwa [hag j hj.1 hj.2.1 hj.2.2] at h

/-- The value of an edge at a labelling is the sum of its contributions there. -/
theorem edgeValue_eq_sum {T' : CircleTable} {e : ℕ × ChainGroup} {L' : ℕ}
    (hL' : L' < 2 ^ T'.num) (hcov : CoversAfter e.2.1 T' e.1) :
    edgeValue T' L' e =
      ((edgeTerms T' e).map fun p => if p.1 = L' then p.2 else 0).sum := by
  unfold edgeValue edgeTerms
  induction e.2.2 with
  | nil => simp
  | cons p ts ih =>
    rw [List.map_cons, List.sum_cons, mul_add, ih, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map]
    congr 1
    have hnd : (edgeTargets e.2.1 T' e.1 p.1).Nodup := List.nodup_dedup _
    refine Eq.trans ?_ (sum_map_ite_eq hnd L' fun x =>
      edgeSignNum e.2.1.bits e.1 * (p.2 * edgeCoeff e.2.1 T' e.1 p.1 x)).symm
    by_cases h : L' ∈ edgeTargets e.2.1 T' e.1 p.1
    · rw [if_pos h]
    · rw [if_neg h, show edgeCoeff e.2.1 T' e.1 p.1 L' = 0 from
        not_not.1 fun hne => h (mem_edgeTargets hL' hcov hne)]
      ring

/-- A sum over the contributions of several edges is the sum of the sums for each edge. -/
theorem sum_flatMap_eq (f : ℕ × ℤ → ℤ) (l : List (ℕ × ChainGroup)) (T' : CircleTable) :
    ((l.flatMap (edgeTerms T')).map f).sum = (l.map fun e => ((edgeTerms T' e).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

/-- The check term by term gives the check at every labelling. -/
theorem SparseClosedAt.closedAt {n : ℕ} {S : List ChainGroup} {T' : CircleTable}
    (h : SparseClosedAt n S T') : ClosedAt n S T' := by
  refine ⟨fun e he => (h.1 e he).1, fun L' hL' => ?_⟩
  have hzero := sum_eq_zero_of_cancelsBelow h.2.2 L'
  rw [List.map_congr_left fun e he => edgeValue_eq_sum hL' (h.1 e he).2, ← sum_flatMap_eq]
  refine Eq.trans ?_ hzero
  have hlt := h.2.1
  generalize hl : (edgesInto n T' S).flatMap (edgeTerms T') = l at hlt
  clear hl hzero h
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih fun q hq => hlt q (List.mem_cons_of_mem _ hq),
      List.filter_cons]
    rw [Nat.mod_eq_of_lt (hlt p List.mem_cons_self), Nat.mod_eq_of_lt hL']
    by_cases hp : p.1 = L' <;> simp [hp]

end KhovanovB
