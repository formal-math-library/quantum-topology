/-
Round trips and chains that tell vectors apart, checked in packed numbers.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelCompare
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelJoint

/-!
# Round trips and joint injectivity in packed numbers

The conditions under which the map of a chain is an involution, and under which two chains tell
vectors apart, are checked for packed colourings and at the decreasing pairs of pigments.

* `GlFoam.BraidModel.isRoundTrip_of_quickTrip`: round trips.
* `GlFoam.BraidModel.isJointlyInjective_of_quickJoint`: chains that tell vectors apart.
-/

namespace GlFoam.BraidModel

open Numerals QuickDecide

/-! ### Values at pairs of pigments -/

/-- Two values are equal at the decreasing pairs of pigments. -/
def sameValues (E F : ℕ → ℕ → ℤ) : Bool :=
  allBelow 4 fun a => allBelow a fun b => decide (E a b = F a b)

/-- The decreasing pairs suffice. -/
theorem all_of_sameValues {E E' F : ℕ → ℕ → ℤ} (e : sameValues E F = true)
    (h : ∀ a < 4, ∀ b < 4, E' a b = E a b) (hE : ∀ a b, E' a b = E' b a)
    (hE' : ∀ a, E' a a = 0) (hF : ∀ a b, F a b = F b a) (hF' : ∀ a, F a a = 0) :
    ((List.range 4).all fun a => (List.range 4).all fun b => E' a b == F a b) = true := by
  simp only [sameValues, allBelow_iff, decide_eq_true_eq] at e
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro a ha b hb
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · rw [hE, hF, h b hb a ha, e b hb a hab]
  · rw [hE', hF']
  · rw [h a ha b hb, e a ha b hab]

/-- The values of a split. -/
def splitValue (a b c x y : ℕ) : ℤ :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2
  else if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then -2 else 0

theorem splitValue_comm (a b c x y : ℕ) : splitValue a b c x y = splitValue a b c y x :=
  if_congr (by omega) rfl (if_congr (by omega) rfl rfl)

theorem splitValue_self {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (x : ℕ) :
    splitValue a b c x x = 0 := by
  rw [splitValue, if_neg (by omega), if_neg (by omega)]

/-- The three lower legs have the pigments in their order. -/
def isNamed (p : ℕ) : Bool := allBelow 3 fun t => Nat.beq (cell p (Nat.add 21 t)) (Nat.pow 2 t)

theorem legs_unpack {p : ℕ} (h : isNamed p = true) :
    ((List.range 3).all fun t => (unpack p).getD (21 + t) 0 == 2 ^ t) = true := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro t ht
  rw [getD_unpack (by omega)]
  exact Nat.beq_eq.mp (allBelow_iff.1 h t ht)

/-! ### Round trips -/

/-- The packed chains over a packed web return, one flat or two split ones over a colouring. -/
def quickTrip (w : ℕ) (P : List Step) : Bool :=
  isInside P && allOf (quickColourings w) fun p =>
    (allOf (packedHistories P p) fun h => sameEntries (packedTop p h) p) &&
    match packedHistories P p with
    | [h] => sameValues (packedEuler · · P p h) fun _ _ => 0
    | [h, h'] => isNamed p && [(0, 1, 2), (1, 2, 0), (2, 0, 1)].any fun x =>
          sameValues (packedEuler · · P p h) (splitValue x.1 x.2.1 x.2.2) &&
            sameValues (packedEuler · · P p h') (splitValue x.2.1 x.1 x.2.2)
    | _ => false

/-- **The packed check of a round trip.** -/
theorem isRoundTrip_of_quickTrip {w : ℕ} {P : List Step} (hw : lastWeb P (unpack w) = unpack w)
    (e : quickTrip w P = true) : isRoundTrip (unpack w) P = true := by
  simp only [quickTrip, Bool.and_eq_true, allOf_iff] at e
  obtain ⟨hP, e⟩ := e
  replace hP := lt_of_isInside hP
  rw [isRoundTrip, hw, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro μ hμ
  rw [← map_quickColourings] at hμ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hμ
  obtain ⟨ht, e⟩ := e p hp
  have flat : ∀ {h F}, sameValues (packedEuler · · P p h) F = true → (∀ a b, F a b = F b a) →
      (∀ a, F a a = 0) → ((List.range 4).all fun a => (List.range 4).all fun b =>
        euler (separates a b) P (unpack p) (unpackChain h) == F a b) = true := fun e =>
    all_of_sameValues e (fun a ha b hb => euler_unpack ha hb hP p _)
      (fun a b => by rw [separates_comm]) fun a => euler_separates_self a P _ _
  rw [histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide), Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun h hh => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    rw [top_unpack, beq_iff_eq]
    exact sameEntries_iff.1 (ht k hk)
  · split at e
    · next h eh =>
      rw [eh]
      exact flat e (fun _ _ => rfl) fun _ => rfl
    · next h h' eh =>
      rw [eh]
      rw [Bool.and_eq_true, List.any_eq_true] at e
      obtain ⟨el, x, hx, es⟩ := e
      have ne : ∀ x ∈ [(0, 1, 2), (1, 2, 0), (2, 0, 1)], x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
          x.2.1 ≠ x.2.2 := by decide
      obtain ⟨n₁, n₂, n₃⟩ := ne x hx
      rw [Bool.and_eq_true] at es
      exact (Bool.and_eq_true ..).mpr ⟨legs_unpack el, List.any_eq_true.2 ⟨x, hx,
        (Bool.and_eq_true ..).mpr ⟨flat es.1 (splitValue_comm _ _ _) (splitValue_self n₁ n₂),
          flat es.2 (splitValue_comm _ _ _) (splitValue_self n₁.symm n₃)⟩⟩⟩
    · exact absurd e Bool.false_ne_true

/-! ### Chains that tell vectors apart -/

/-- The packed chains over a packed web that lead to the masks `t`. -/
def packedColumn (w : ℕ) (P : List Step) (t : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  (quickColourings w).flatMap fun p => (chainsTo P p t).map (p, ·)

/-- The masks of a packed colouring and of a packed chain over it. -/
def unpackPair (x : ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × List ℕ) :=
  (unpack x.1, unpackChain x.2)

/-- The packed columns. -/
theorem map_packedColumn {P : List Step} (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) (w t : ℕ) :
    (packedColumn w P t).map unpackPair = column (unpack w) P (unpack t) := by
  rw [packedColumn, column, ← map_quickColourings, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  rw [← map_chainsTo hP, List.map_map, List.map_map]
  rfl

/-- A packed colouring alone leads to some masks at the top. -/
def quickAlone (w : ℕ) (P : List Step) (p : ℕ) : Bool :=
  (packedHistories P p).any fun h => Nat.beq 1 (packedColumn w P (packedTop p h)).length

/-- A chain is in the column of its top. -/
theorem mem_packedColumn {w p : ℕ} {P : List Step} {h : List (ℕ × ℕ)} (hp : p ∈ quickColourings w)
    (hh : h ∈ packedHistories P p) : (p, h) ∈ packedColumn w P (packedTop p h) :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem (List.mem_filter.2 ⟨hh, sameEntries_iff.2 rfl⟩)⟩

/-- The packed check of a colouring alone. -/
theorem isAlone_of_quickAlone {w p : ℕ} {P : List Step} (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hp : p ∈ quickColourings w) (e : quickAlone w P p = true) :
    isAlone (unpack w) P (unpack p) = true := by
  obtain ⟨h, hh, e⟩ := List.any_eq_true.1 e
  have hm := mem_packedColumn hp hh
  obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 (Nat.beq_eq.mp e).symm
  rw [ex, List.mem_singleton] at hm
  subst hm
  rw [isAlone, histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide), List.any_map]
  refine List.any_eq_true.2 ⟨h, hh, ?_⟩
  rw [Function.comp_apply, top_unpack, ← map_packedColumn hP, ex, beq_iff_eq]
  rfl

/-- The members of a packed column over other masks than `p`. -/
def columnOff (w : ℕ) (P : List Step) (p : ℕ) (h : List (ℕ × ℕ)) : List (ℕ × List (ℕ × ℕ)) :=
  (packedColumn w P (packedTop p h)).filter fun x => !sameEntries x.1 p

/-- Two packed colourings share their columns in both chains with cross products that differ. -/
def quickPaired (w : ℕ) (P Q : List Step) (p : ℕ) : Bool :=
  isNamed p && (packedHistories P p).any fun h => (packedHistories Q p).any fun k =>
    Nat.beq 2 (packedColumn w P (packedTop p h)).length &&
    Nat.beq 2 (packedColumn w Q (packedTop p k)).length &&
    match columnOff w P p h, columnOff w Q p k with
    | [(q, h')], [(q', k')] => sameEntries q q' &&
        [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].any fun x =>
          sameValues (fun a b => packedEuler a b P p h + packedEuler a b Q q k' -
            (packedEuler a b P q h' + packedEuler a b Q p k)) (splitValue x.1 x.2.1 x.2.2)
    | _, _ => false

/-- A column of two members, one of them over other masks. -/
theorem column_eq_of_columnOff {w p q : ℕ} {P : List Step} {h h' : List (ℕ × ℕ)}
    (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) (hp : p ∈ quickColourings w)
    (hh : h ∈ packedHistories P p)
    (e : Nat.beq 2 (packedColumn w P (packedTop p h)).length = true)
    (eq : columnOff w P p h = [(q, h')]) :
    ((column (unpack w) P (top (unpack p) (unpackChain h))).filter fun x => x.1 != unpack p) =
        [(unpack q, unpackChain h')] ∧
      ((column (unpack w) P (top (unpack p) (unpackChain h))).filter fun x => x.1 == unpack p) =
        [(unpack p, unpackChain h)] := by
  rw [top_unpack, ← map_packedColumn hP, List.filter_map, List.filter_map]
  have same : ∀ x : ℕ × List (ℕ × ℕ), ((unpackPair x).1 == unpack p) = sameEntries x.1 p :=
    fun x => by rw [Bool.eq_iff_iff, beq_iff_eq, sameEntries_iff]; rfl
  have e₁ : (packedColumn w P (packedTop p h)).filter ((fun x => x.1 != unpack p) ∘ unpackPair) =
      [(q, h')] := by
    rw [← eq]
    exact List.filter_congr fun x _ => congrArg not (same x)
  refine ⟨by rw [e₁]; rfl, ?_⟩
  have e₂ : ((fun x : List ℕ × List (ℕ × List ℕ) => x.1 == unpack p) ∘ unpackPair) =
      fun x => sameEntries x.1 p := funext same
  rw [e₂]
  have hl := List.length_eq_length_filter_add (l := packedColumn w P (packedTop p h))
    fun x => sameEntries x.1 p
  have eq' := eq
  rw [columnOff] at eq'
  rw [eq', ← Nat.beq_eq.mp e] at hl
  obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 (Nat.succ.inj hl).symm
  have hm : (p, h) ∈ (packedColumn w P (packedTop p h)).filter fun x => sameEntries x.1 p :=
    List.mem_filter.2 ⟨mem_packedColumn hp hh, sameEntries_iff.2 rfl⟩
  rw [ex, List.mem_singleton] at hm
  rw [ex, ← hm]
  rfl

/-- The packed check of two colourings that share their columns. -/
theorem isPaired_of_quickPaired {w p : ℕ} {P Q : List Step} (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hQ : ∀ s ∈ Q, ∀ x ∈ s.walk, x.1 < 21) (hp : p ∈ quickColourings w)
    (e : quickPaired w P Q p = true) : isPaired (unpack w) P Q (unpack p) = true := by
  rw [quickPaired, Bool.and_eq_true] at e
  obtain ⟨el, e⟩ := e
  obtain ⟨h, hh, e⟩ := List.any_eq_true.1 e
  obtain ⟨k, hk, e⟩ := List.any_eq_true.1 e
  rw [Bool.and_eq_true, Bool.and_eq_true] at e
  obtain ⟨⟨e₁, e₂⟩, e⟩ := e
  split at e
  · next q h' q' k' eP eQ =>
    rw [Bool.and_eq_true, List.any_eq_true, sameEntries_iff] at e
    obtain ⟨eq, x, hx, ev⟩ := e
    have ne : ∀ x ∈ [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)],
        x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 := by decide
    obtain ⟨n₁, n₂⟩ := ne x hx
    obtain ⟨cP, cP'⟩ := column_eq_of_columnOff hP hp hh e₁ eP
    obtain ⟨cQ, cQ'⟩ := column_eq_of_columnOff hQ hp hk e₂ eQ
    rw [isPaired, legs_unpack el, Bool.true_and,
      histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide),
      histories_unpack fun s hs x hx => (hQ s hs x hx).trans (by decide), List.any_map]
    refine List.any_eq_true.2 ⟨h, hh, ?_⟩
    rw [Function.comp_apply, List.any_map]
    refine List.any_eq_true.2 ⟨k, hk, ?_⟩
    rw [Function.comp_apply, cP, cQ, cP', cQ']
    simp only [eq, beq_self_eq_true, Bool.true_and]
    refine List.any_eq_true.2 ⟨x, hx, all_of_sameValues ev (fun a ha b hb => ?_) (fun a b => ?_)
      (fun a => ?_) (splitValue_comm _ _ _) (splitValue_self n₁ n₂)⟩
    · simp only [euler_unpack ha hb hP, euler_unpack ha hb hQ, ← eq]
    · simp only [separates_comm a b]
    · simp only [euler_separates_self]
      rfl
  · exact absurd e Bool.false_ne_true

/-- Two packed chains tell the vectors on the colourings of a packed web apart. -/
def quickJoint (w : ℕ) (P Q : List Step) : Bool :=
  isInside P && isInside Q && allOf (quickColourings w) fun p =>
    allBelow 3 (fun t => (choices (21 + t) (cell w (21 + t))).contains (cell p (21 + t))) &&
      (quickAlone w P p || quickAlone w Q p || quickPaired w P Q p)

/-- **The packed check that chains tell vectors apart.** -/
theorem isJointlyInjective_of_quickJoint {w : ℕ} {P Q : List Step} (e : quickJoint w P Q = true) :
    isJointlyInjective (unpack w) P Q = true := by
  simp only [quickJoint, Bool.and_eq_true, allOf_iff, allBelow_iff] at e
  obtain ⟨⟨hP, hQ⟩, e⟩ := e
  replace hP := lt_of_isInside hP
  replace hQ := lt_of_isInside hQ
  rw [isJointlyInjective, List.all_eq_true]
  intro μ hμ
  rw [← map_quickColourings] at hμ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hμ
  obtain ⟨hl, e⟩ := e p hp
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht := List.mem_range.1 ht
    rw [getD_unpack (by omega), getD_unpack (by omega)]
    exact hl t ht
  · simp only [Bool.or_eq_true] at e ⊢
    exact e.imp (Or.imp (isAlone_of_quickAlone hP hp) (isAlone_of_quickAlone hQ hp))
      (isPaired_of_quickPaired hP hQ hp)

end GlFoam.BraidModel
