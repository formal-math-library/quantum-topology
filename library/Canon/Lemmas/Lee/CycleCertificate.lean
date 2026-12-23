/-
A check, in natural numbers, of a cycle of Lee's complex that bounds Rasmussen's invariant.
-/
import Canon.Lemmas.Lee.CircleTable
import Canon.Lemmas.Lee.GradingBounds

/-!
# Certificates of Lee cycles

A chain of Lee's complex is given by tables of the states that carry it, each with a list of
labellings and coefficients.  Finitely many equations between integers show that such a chain is
a cycle with a nonzero canonical coordinate, and so bound Rasmussen's invariant from below.

* `KhovanovB.CircleTable.exists_eq_termState`: every enhanced state of a tabled state is a term.
* `KhovanovB.CircleTable.leeIncidence_termState`: Lee's matrix between two terms, in natural
  numbers.
* `KhovanovB.le_rasmussenS_of_certificate`: the bound given by a checked chain.
-/

namespace KhovanovB

open Diagram Finset

/-- A piece of a chain: the table of a state and labellings with coefficients. -/
abbrev ChainGroup : Type := CircleTable × List (ℕ × ℤ)

namespace CircleTable

/-- The enhanced state of a table and a labelling, whose bit `j` is the label of the circle
number `j`. -/
def termState (D : PD) (T : CircleTable) (L : ℕ) : EnhancedState D :=
  ⟨stateOf D T.bits, fun C => L.testBit (circleId T C)⟩

/-- The state of `T'` is that of `T` with the crossing `c` changed to the 1-smoothing. -/
def IsEdgeTo (T T' : CircleTable) (c : ℕ) : Prop :=
  T.bits.testBit c = false ∧ T.bits ||| 2 ^ c = T'.bits

instance (T T' : CircleTable) (c : ℕ) : Decidable (T.IsEdgeTo T' c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Away from the crossing `c`, the circle of a dart in the second table is that of the chosen
dart of its circle in the first. -/
def Agree (n : ℕ) (T T' : CircleTable) (c : ℕ) : Prop :=
  ∀ i < 4 * n, T.id i ≠ T.id (4 * c) → T.id i ≠ T.id (4 * c + 2) →
    T'.id i = T'.id (T.rep (T.id i))

instance (n : ℕ) (T T' : CircleTable) (c : ℕ) : Decidable (Agree n T T' c) :=
  inferInstanceAs (Decidable (∀ i < _, _))

/-- The entry of the edge map at two labellings, without sign. -/
def edgeCoeff (T T' : CircleTable) (c L L' : ℕ) : ℤ :=
  if ∀ j < T.num, j ≠ T.id (4 * c) → j ≠ T.id (4 * c + 2) →
      L'.testBit (T'.id (T.rep j)) = L.testBit j then
    if T.id (4 * c) ≠ T.id (4 * c + 2) ∧ T'.id (4 * c) = T'.id (4 * c + 2) then
      leeMulCoeff (L.testBit (T.id (4 * c))) (L.testBit (T.id (4 * c + 2)))
        (L'.testBit (T'.id (4 * c)))
    else if T.id (4 * c) = T.id (4 * c + 2) ∧ T'.id (4 * c) ≠ T'.id (4 * c + 2) then
      leeComulCoeff (L.testBit (T.id (4 * c))) (L'.testBit (T'.id (4 * c)))
        (L'.testBit (T'.id (4 * c + 2)))
    else 0
  else 0

/-- The sign of the edge of the crossing `c` at a state given by its bits. -/
def edgeSignNum (m c : ℕ) : ℤ := (-1) ^ ((range c).filter fun k => m.testBit k = true).card

/-- The degree of a term. -/
def degreeNum (n : ℕ) (T : CircleTable) (L : ℕ) : ℤ :=
  ((range T.num).filter fun j => L.testBit j = false).card -
    ((range T.num).filter fun j => L.testBit j = true).card +
      ((range n).filter fun k => T.bits.testBit k = true).card

variable {D : PD} (K : Numbering D) {depth : ℕ} {T T' : CircleTable}

/-- The sign of an edge, read off the bits. -/
theorem edgeSign_stateOf (m : ℕ) (c : D.Crossing) :
    edgeSign (stateOf D m) c = edgeSignNum m c.val := by
  refine congrArg ((-1 : ℤ) ^ ·) (card_bij (fun k _ => k.val) ?_ ?_ ?_)
  · exact fun k hk => mem_filter.2 ⟨mem_range.2 (mem_filter.1 hk).2.1, (mem_filter.1 hk).2.2⟩
  · exact fun a _ b _ h => Fin.ext h
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    exact ⟨⟨k, hk.1.trans c.isLt⟩, mem_filter.2 ⟨mem_univ _, hk.1, hk.2⟩, rfl⟩

variable (hT : T.IsValid D.numCrossings K.edge K.over depth)

include hT

/-- A count of the circles is a count of their numbers. -/
theorem card_filter_circle (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun C : D.Circle (stateOf D T.bits) => p (circleId T C)).card =
      ((range T.num).filter p).card := by
  have hb := bijective_circle K hT
  refine card_bij (fun C _ => circleId T C) ?_ ?_ ?_
  · intro C hC
    simp only [mem_filter, mem_range] at hC ⊢
    exact ⟨circleId_lt K hT C, hC.2⟩
  · exact fun a _ b _ h => hb.1 (Fin.ext h)
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    obtain ⟨C, hC⟩ := hb.2 ⟨j, hj.1⟩
    have hCj : circleId T C = j := congrArg Fin.val hC
    exact ⟨C, by simp [hCj, hj.2], hCj⟩

/-- The degree of a term, in natural numbers. -/
theorem qDegree_termState (L : ℕ) :
    (termState D T L).qDegree = degreeNum D.numCrossings T L := by
  unfold EnhancedState.qDegree EnhancedState.height degreeNum
  have h1 := card_filter_circle K hT fun j => L.testBit j = false
  have h2 := card_filter_circle K hT fun j => L.testBit j = true
  have h3 : (univ.filter fun c : D.Crossing => (termState D T L).state c = true).card =
      ((range D.numCrossings).filter fun k => T.bits.testBit k = true).card := by
    refine card_bij (fun k _ => k.val) ?_ ?_ ?_
    · exact fun k hk => mem_filter.2 ⟨mem_range.2 k.isLt, (mem_filter.1 hk).2⟩
    · exact fun a _ b _ h => Fin.ext h
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      exact ⟨⟨k, hk.1⟩, mem_filter.2 ⟨mem_univ _, hk.2⟩, rfl⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg Nat.cast h1) (congrArg Nat.cast h2))
    (congrArg Nat.cast h3)

/-- Every enhanced state of a tabled state is a term. -/
theorem exists_eq_termState (y : EnhancedState D) (hy : y.state = stateOf D T.bits) :
    ∃ L < 2 ^ T.num, y = termState D T L := by
  obtain ⟨s, f⟩ := y
  subst hy
  let e := Equiv.ofBijective _ (bijective_circle K hT)
  refine ⟨Nat.ofBits fun j => f (e.symm j), Nat.ofBits_lt_two_pow _, ?_⟩
  unfold termState
  congr 1
  funext C
  rw [Nat.testBit_ofBits_lt _ _ (circleId_lt K hT C)]
  exact congrArg f (e.symm_apply_apply C).symm

/-- The label of the circle through a dart in a term. -/
theorem label_termState (L : ℕ) (d : D.Dart) :
    (termState D T L).label (D.dartCircle (stateOf D T.bits) d) =
      L.testBit (T.id (D.dartRank d)) :=
  congrArg L.testBit (circleId_dartCircle K hT d)

variable (hT' : T'.IsValid D.numCrossings K.edge K.over depth)

include hT'

/-- The entry of one edge of Lee's matrix between two terms. -/
theorem edgeIncidence_termState (c : D.Crossing)
    (hag : T.IsEdgeTo T' c.val → Agree D.numCrossings T T' c.val) (L L' : ℕ) :
    edgeIncidence leeMulCoeff leeComulCoeff D c (termState D T L) (termState D T' L') =
      if T.IsEdgeTo T' c.val then edgeCoeff T T' c.val L L' else 0 := by
  have h0 : D.dartRank (c, 0) = 4 * c.val := rfl
  have h2 : D.dartRank (c, 2) = 4 * c.val + 2 := rfl
  by_cases he : T.IsEdgeTo T' c.val
  · rw [if_pos he]
    have hs : stateOf D T'.bits = Function.update (stateOf D T.bits) c true := by
      rw [update_stateOf, he.2]
    have hl : ∀ l : Fin D.loops, False := fun l => by
      have := K.loops_eq
      exact absurd l.isLt (by omega)
    have hiff : ((termState D T L).state c = false ∧
        (termState D T' L').state = Function.update (termState D T L).state c true ∧
        (∀ d : D.Dart, D.dartCircle (termState D T L).state d ≠
            D.dartCircle (termState D T L).state (c, 0) →
          D.dartCircle (termState D T L).state d ≠ D.dartCircle (termState D T L).state (c, 2) →
          (termState D T' L').label (D.dartCircle (termState D T' L').state d) =
            (termState D T L).label (D.dartCircle (termState D T L).state d)) ∧
        ∀ l : Fin D.loops, (termState D T' L').label (D.loopCircle (termState D T' L').state l) =
          (termState D T L).label (D.loopCircle (termState D T L).state l)) ↔
        ∀ j < T.num, j ≠ T.id (4 * c.val) → j ≠ T.id (4 * c.val + 2) →
          L'.testBit (T'.id (T.rep j)) = L.testBit j := by
      constructor
      · rintro ⟨-, -, h, -⟩ j hj hja hjb
        obtain ⟨d, hd⟩ := exists_dartRank_eq (hT.2.2 j hj).1
        have hdj : T.id (D.dartRank d) = j := by rw [hd, (hT.2.2 j hj).2]
        have := h d
          (fun e => hja (by rw [← hdj, ← h0]; exact (id_eq_iff K hT d (c, 0)).2 e))
          (fun e => hjb (by rw [← hdj, ← h2]; exact (id_eq_iff K hT d (c, 2)).2 e))
        rw [← hd, ← label_termState K hT' L', ← hdj, ← label_termState K hT L]
        exact this
      · refine fun h => ⟨he.1, hs, fun d hda hdb => ?_, fun l => (hl l).elim⟩
        have ha : T.id (D.dartRank d) ≠ T.id (4 * c.val) := fun e =>
          hda ((id_eq_iff K hT d (c, 0)).1 (by rw [h0]; exact e))
        have hb : T.id (D.dartRank d) ≠ T.id (4 * c.val + 2) := fun e =>
          hdb ((id_eq_iff K hT d (c, 2)).1 (by rw [h2]; exact e))
        exact (label_termState K hT' L' d).trans
          (((congrArg L'.testBit (hag he _ (dartRank_lt d) ha hb)).trans
            (h _ (hT.2.1 _ (dartRank_lt d)).2.2.1 ha hb)).trans (label_termState K hT L d).symm)
    unfold edgeIncidence edgeCoeff
    refine if_congr hiff ?_ rfl
    have e1 := (id_eq_iff K hT (c, 0) (c, 2)).symm
    have e2 := (id_eq_iff K hT' (c, 0) (c, 2)).symm
    rw [h0, h2] at e1 e2
    show (if D.dartCircle (stateOf D T.bits) (c, 0) ≠ D.dartCircle (stateOf D T.bits) (c, 2) ∧
        D.dartCircle (stateOf D T'.bits) (c, 0) = D.dartCircle (stateOf D T'.bits) (c, 2) then
      leeMulCoeff ((termState D T L).label (D.dartCircle (stateOf D T.bits) (c, 0)))
        ((termState D T L).label (D.dartCircle (stateOf D T.bits) (c, 2)))
        ((termState D T' L').label (D.dartCircle (stateOf D T'.bits) (c, 0)))
      else if D.dartCircle (stateOf D T.bits) (c, 0) = D.dartCircle (stateOf D T.bits) (c, 2) ∧
        D.dartCircle (stateOf D T'.bits) (c, 0) ≠ D.dartCircle (stateOf D T'.bits) (c, 2) then
      leeComulCoeff ((termState D T L).label (D.dartCircle (stateOf D T.bits) (c, 0)))
        ((termState D T' L').label (D.dartCircle (stateOf D T'.bits) (c, 0)))
        ((termState D T' L').label (D.dartCircle (stateOf D T'.bits) (c, 2)))
      else 0) = _
    rw [label_termState K hT, label_termState K hT, label_termState K hT',
      label_termState K hT', h0, h2]
    simp only [ne_eq, e1, e2]
  · rw [if_neg he]
    unfold edgeIncidence
    rw [if_neg]
    rintro ⟨h1, h3, -, -⟩
    refine he ⟨h1, (stateOf_inj ?_ hT'.1 ?_)⟩
    · exact Nat.or_lt_two_pow hT.1 (Nat.pow_lt_pow_right (by omega) c.isLt)
    · exact (update_stateOf T.bits c).symm.trans h3.symm

/-- Lee's matrix between two terms, in natural numbers. -/
theorem leeIncidence_termState
    (hag : ∀ c < D.numCrossings, T.IsEdgeTo T' c → Agree D.numCrossings T T' c) (L L' : ℕ) :
    leeIncidence D (termState D T L) (termState D T' L') = ∑ c ∈ range D.numCrossings,
      if T.IsEdgeTo T' c then edgeSignNum T.bits c * edgeCoeff T T' c L L' else 0 := by
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun c =>
    if T.IsEdgeTo T' c then edgeSignNum T.bits c * edgeCoeff T T' c L L' else 0) D.numCrossings)
  unfold leeIncidence cubeIncidence
  refine sum_congr rfl fun c _ => ?_
  rw [edgeIncidence_termState K hT hT' c (hag c.val c.isLt), mul_ite, mul_zero,
    show edgeSign (termState D T L).state c = edgeSignNum T.bits c.val from
      edgeSign_stateOf T.bits c]

end CircleTable

open CircleTable

/-- The chain given by groups of terms. -/
def chainOf (D : PD) (S : List ChainGroup) : EnhancedState D → ℚ :=
  (S.map fun g =>
    (g.2.map fun p => (p.2 : ℚ) • Pi.single (termState D g.1 p.1) (1 : ℚ)).sum).sum

/-- The edges from the groups of a chain into a state. -/
def edgesInto (n : ℕ) (T' : CircleTable) (S : List ChainGroup) : List (ℕ × ChainGroup) :=
  S.flatMap fun g =>
    ((List.range n).filter fun c => decide (g.1.IsEdgeTo T' c)).map fun c => (c, g)

/-- The contribution of one edge to the coefficient of a labelling in the differential. -/
def edgeValue (T' : CircleTable) (L' : ℕ) (e : ℕ × ChainGroup) : ℤ :=
  edgeSignNum e.2.1.bits e.1 *
    (e.2.2.map fun p => p.2 * edgeCoeff e.2.1 T' e.1 p.1 L').sum

/-- The check at one state: every edge into it agrees away from its crossing and the coefficient
of every labelling in the differential is zero. -/
def ClosedAt (n : ℕ) (S : List ChainGroup) (T' : CircleTable) : Prop :=
  (∀ e ∈ edgesInto n T' S, Agree n e.2.1 T' e.1) ∧
    ∀ L' < 2 ^ T'.num, ((edgesInto n T' S).map (edgeValue T' L')).sum = 0

instance (n : ℕ) (S : List ChainGroup) (T' : CircleTable) : Decidable (ClosedAt n S T') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The product of the signs of two labellings. -/
def chiNum (num L L' : ℕ) : ℤ :=
  ∏ j ∈ range num, if (L.testBit j && L'.testBit j) = true then -1 else 1

variable {D : PD}

/-- A linear functional on a chain. -/
theorem map_chainOf (f : (EnhancedState D → ℚ) →ₗ[ℚ] ℚ) (S : List ChainGroup) :
    f (chainOf D S) = (S.map fun g =>
      (g.2.map fun p => (p.2 : ℚ) * f (Pi.single (termState D g.1 p.1) 1)).sum).sum := by
  simp only [chainOf, map_list_sum, List.map_map, Function.comp_def, map_smul, smul_eq_mul]

/-- A filtered list sum is a sum of guarded terms. -/
theorem sum_map_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℤ) :
    (((List.range n).filter fun c => decide (p c)).map f).sum =
      ∑ c ∈ range n, if p c then f c else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, sum_range_succ,
      ih]
    by_cases hp : p n <;> simp [hp]

/-- The coefficient of a term of a tabled state in the differential of one group. -/
theorem leeDifferential_group (K : Numbering D) {depth : ℕ} {T T' : CircleTable}
    (hT : T.IsValid D.numCrossings K.edge K.over depth)
    (hT' : T'.IsValid D.numCrossings K.edge K.over depth)
    (hag : ∀ c < D.numCrossings, T.IsEdgeTo T' c → Agree D.numCrossings T T' c) (L' : ℕ)
    (ts : List (ℕ × ℤ)) :
    (ts.map fun p => (p.2 : ℚ) *
        leeDifferential D (Pi.single (termState D T p.1) 1) (termState D T' L')).sum =
      ((∑ c ∈ range D.numCrossings, if T.IsEdgeTo T' c then edgeSignNum T.bits c *
        (ts.map fun p => p.2 * edgeCoeff T T' c p.1 L').sum else 0 : ℤ) : ℚ) := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    have hsingle : leeDifferential D (Pi.single (termState D T p.1) 1) (termState D T' L') =
        (leeIncidence D (termState D T p.1) (termState D T' L') : ℚ) := by
      rw [leeDifferential_apply, sum_eq_single (termState D T p.1)]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [List.map_cons, List.sum_cons, hsingle, leeIncidence_termState K hT hT' hag, ih,
      ← Int.cast_mul, ← Int.cast_add]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [List.map_cons, List.sum_cons]
    split
    · ring
    · simp

/-- The coefficient of a term of a tabled state in the differential of a chain. -/
theorem leeDifferential_chainOf (K : Numbering D) {depth : ℕ} {S : List ChainGroup}
    {T' : CircleTable} (hS : ∀ g ∈ S, g.1.IsValid D.numCrossings K.edge K.over depth)
    (hT' : T'.IsValid D.numCrossings K.edge K.over depth)
    (hag : ∀ e ∈ edgesInto D.numCrossings T' S, Agree D.numCrossings e.2.1 T' e.1) (L' : ℕ) :
    leeDifferential D (chainOf D S) (termState D T' L') =
      (((edgesInto D.numCrossings T' S).map (edgeValue T' L')).sum : ℤ) := by
  have h := map_chainOf ((LinearMap.proj (termState D T' L')) ∘ₗ leeDifferential D) S
  refine h.trans ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  clear h
  induction S with
  | nil => simp [edgesInto]
  | cons g S ih =>
    have he : edgesInto D.numCrossings T' (g :: S) =
        (((List.range D.numCrossings).filter fun c => decide (g.1.IsEdgeTo T' c)).map
          fun c => (c, g)) ++ edgesInto D.numCrossings T' S := rfl
    rw [he] at hag ⊢
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, Int.cast_add,
      ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
        (fun e h => hag e (List.mem_append_right _ h)), List.map_map]
    congr 1
    have hag' : ∀ c < D.numCrossings, g.1.IsEdgeTo T' c → Agree D.numCrossings g.1 T' c :=
      fun c hc hedge => hag (c, g) (List.mem_append_left _ (List.mem_map.2
        ⟨c, List.mem_filter.2 ⟨List.mem_range.2 hc, decide_eq_true hedge⟩, rfl⟩))
    rw [sum_map_filter_range]
    exact leeDifferential_group K (hS g List.mem_cons_self) hT' hag' L' g.2

/-- The value of a chain at a colouring of a state that only its first group meets. -/
theorem leeCoord_chainOf (K : Numbering D) {depth : ℕ} {T : CircleTable} {ts : List (ℕ × ℤ)}
    {S : List ChainGroup} (hT : T.IsValid D.numCrossings K.edge K.over depth)
    (hS : ∀ g ∈ S, g.1.IsValid D.numCrossings K.edge K.over depth ∧ g.1.bits ≠ T.bits)
    (L₀ : ℕ) :
    leeCoord (termState D T L₀) (chainOf D ((T, ts) :: S)) =
      ((ts.map fun p => p.2 * chiNum T.num p.1 L₀).sum : ℤ) := by
  rw [map_chainOf, List.map_cons, List.sum_cons]
  have h0 : (S.map fun g => (g.2.map fun p =>
      (p.2 : ℚ) * leeCoord (termState D T L₀) (Pi.single (termState D g.1 p.1) 1)).sum).sum =
        0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    rw [leeCoord_apply, sum_eq_zero, mul_zero]
    intro ε _
    rw [Pi.single_eq_of_ne, zero_mul]
    intro h
    exact (hS g hg).2 (stateOf_inj (hS g hg).1.1 hT.1 (congrArg EnhancedState.state h).symm)
  have h1 : ∀ L, leeCoord (termState D T L₀) (Pi.single (termState D T L) 1) =
      (chiNum T.num L L₀ : ℚ) := by
    intro L
    refine (leeCoord_apply _ _).trans ((Fintype.sum_eq_single (termState D T L).label ?_).trans ?_)
    · intro ε hε
      rw [Pi.single_eq_of_ne, zero_mul]
      intro h
      apply hε
      injection h
    · rw [show ((⟨(termState D T L₀).state, (termState D T L).label⟩ : EnhancedState D)) =
          termState D T L from rfl, Pi.single_eq_same (M := fun _ => ℚ), one_mul, chiNum,
        Int.cast_prod]
      refine Eq.trans ?_ (Fin.prod_univ_eq_prod_range (fun j : ℕ =>
        (((if (L.testBit j && L₀.testBit j) = true then -1 else 1 : ℤ)) : ℚ)) T.num)
      refine Fintype.prod_bijective _ (bijective_circle K hT) _ _ fun C => ?_
      show LeeCube.sg (L.testBit (circleId T C) && L₀.testBit (circleId T C)) = _
      rw [Int.cast_ite]
      simp only [LeeCube.sg, Int.cast_neg, Int.cast_one]
  rw [h0, add_zero]
  simp only [h1]
  induction ts with
  | nil => simp
  | cons p ts ih => simp [ih]

/-- **The bound given by a certificate.**  A checked chain in the term `M` of the `q`-filtration,
with a checked nonzero canonical coordinate, shows `M - 1 ≤ s`. -/
theorem le_rasmussenS_of_certificate (K : Numbering D) (h : D.IsPlanar) (o : D.Orientation)
    {depth L₀ : ℕ} {w M : ℤ} {T₀ : CircleTable} {ts : List (ℕ × ℤ)}
    {S : List ChainGroup}
    {targets : List CircleTable}
    (hw : w = ((univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))
    (hT₀ : T₀.IsValid D.numCrossings K.edge K.over depth)
    (hS : ∀ g ∈ S, g.1.IsValid D.numCrossings K.edge K.over depth ∧ g.1.bits ≠ T₀.bits)
    (htargets : ∀ T ∈ targets, T.IsValid D.numCrossings K.edge K.over depth)
    (hdeg : ∀ g ∈ (T₀, ts) :: S, ∀ p ∈ g.2, M ≤ degreeNum D.numCrossings g.1 p.1 + w)
    (halt : ∀ c < D.numCrossings,
      L₀.testBit (T₀.id (4 * c)) ≠ L₀.testBit (T₀.id (4 * c + 2)))
    (hne : (ts.map fun p => p.2 * chiNum T₀.num p.1 L₀).sum ≠ 0)
    (hcover : ∀ g ∈ (T₀, ts) :: S, ∀ c < D.numCrossings, g.1.bits.testBit c = false →
      g.1.bits ||| 2 ^ c ∈ targets.map CircleTable.bits)
    (hclosed : ∀ T ∈ targets, ClosedAt D.numCrossings ((T₀, ts) :: S) T) :
    M - 1 ≤ rasmussenS D o := by
  have hSv : ∀ g ∈ (T₀, ts) :: S, g.1.IsValid D.numCrossings K.edge K.over depth := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hT₀
    · exact (hS g hg).1
  have hcycle : leeDifferential D (chainOf D ((T₀, ts) :: S)) = 0 := by
    funext y
    by_cases hy : ∃ T ∈ targets, y.state = stateOf D T.bits
    · obtain ⟨T, hT, hs⟩ := hy
      obtain ⟨L', hL', rfl⟩ := exists_eq_termState K (htargets T hT) y hs
      rw [leeDifferential_chainOf K hSv (htargets T hT) (hclosed T hT).1, (hclosed T hT).2 L' hL',
        Int.cast_zero]
      rfl
    · refine (map_chainOf ((LinearMap.proj y) ∘ₗ leeDifferential D) _).trans
        (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      rw [LinearMap.comp_apply, LinearMap.proj_apply, leeDifferential_apply, sum_eq_zero, mul_zero]
      intro z _
      by_cases hz : z = termState D g.1 p.1
      · subst hz
        suffices leeIncidence D (termState D g.1 p.1) y = 0 by rw [this, Int.cast_zero, mul_zero]
        unfold leeIncidence cubeIncidence
        refine sum_eq_zero fun c _ => ?_
        unfold edgeIncidence
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2, -, -⟩
        obtain ⟨T, hT, hb⟩ := List.mem_map.1 (hcover g hg c.val c.isLt h1)
        exact hy ⟨T, hT, by rw [h2, hb]; exact update_stateOf g.1.bits c⟩
      · rw [Pi.single_eq_of_ne hz, zero_mul]
  have hmem : chainOf D ((T₀, ts) :: S) ∈ qFiltration D o M := by
    refine list_sum_mem fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    refine list_sum_mem fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    refine Submodule.smul_mem _ _ ((mem_qFiltration_iff D o _ _).2 fun z hz => ?_)
    obtain rfl : z = termState D g.1 p.1 := by
      by_contra hne'
      exact hz (Pi.single_eq_of_ne hne' _)
    have := hdeg g hg p hp
    rw [qDegree_termState K (hSv g hg)]
    omega
  have halt' : (termState D T₀ L₀).IsAlternating := by
    intro c
    exact fun e => halt c.val c.isLt ((label_termState K hT₀ L₀ (c, 0)).symm.trans
      (e.trans (label_termState K hT₀ L₀ (c, 2))))
  have hcoord : leeCoord (termState D T₀ L₀) (chainOf D ((T₀, ts) :: S)) ≠ 0 := by
    rw [leeCoord_chainOf K hT₀ hS L₀]
    exact_mod_cast hne
  have := le_sMax_of_leeCoord_ne_zero o h hcycle hmem halt' hcoord
  unfold rasmussenS
  omega

end KhovanovB
