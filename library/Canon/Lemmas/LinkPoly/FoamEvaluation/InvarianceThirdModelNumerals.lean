/-
The local model in packed numbers.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModel
import Canon.Lemmas.Logic.Numerals
import Canon.Lemmas.Logic.QuickDecide
import Mathlib.Tactic.IntervalCases

/-!
# The local model in packed numbers

The kernel computes with numbers much faster than with lists.  So the masks of a colouring, or the
thicknesses of a web, are packed into one number, four binary places an edge.  The colourings of a
web and the coloured chains over a colouring are listed with such numbers.

* `GlFoam.BraidModel.unpack`: the entries of a packed number.
* `GlFoam.BraidModel.map_quickColourings`: the packed colourings are the colourings.
* `GlFoam.BraidModel.histories_unpack`: the packed chains are the coloured chains.
-/

namespace GlFoam.BraidModel

open Numerals QuickDecide

/-! ### Folds and choices by the recursors -/

/-- A list folded from the right. -/
def foldOf {α β : Type} (L : List α) (b : β) (f : α → β → β) : β :=
  List.rec b (fun a _ r => f a r) L

/-- A list folded from the left. -/
def foldTo {α β : Type} (L : List α) (b : β) (f : β → α → β) : β :=
  List.rec (motive := fun _ => β → β) id (fun a _ k b => k (f b a)) L b

/-- The first value when two numbers have a binary place in common, else the second. -/
@[macro_inline]
def meet {α : Type} (m n : ℕ) (x y : α) : α :=
  Bool.casesOn (Nat.beq (Nat.land m n) 0) x y

theorem foldOf_eq {α β : Type} (L : List α) (b : β) (f : α → β → β) :
    foldOf L b f = L.foldr f b := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (f a) ih

theorem foldTo_eq {α β : Type} (L : List α) (b : β) (f : β → α → β) :
    foldTo L b f = L.foldl f b := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih => exact ih (f b a)

theorem meet_eq {α : Type} (m n : ℕ) (x y : α) :
    meet m n x y = if m &&& n = 0 then y else x := by
  rw [meet]
  by_cases h : m &&& n = 0
  · rw [if_pos h, show Nat.beq (Nat.land m n) 0 = true from Nat.beq_eq.mpr h]
  · rw [if_neg h, show Nat.beq (Nat.land m n) 0 = false from
      Bool.eq_false_iff.2 fun e => h (Nat.beq_eq.mp e)]

/-! ### Packed colourings -/

/-- The mask on an edge in a packed colouring, four binary places an edge. -/
def cell (p k : ℕ) : ℕ := Nat.land (Nat.shiftRight p (Nat.mul 4 k)) 15

/-- The masks of a packed colouring. -/
def unpack (p : ℕ) : List ℕ := (List.range 27).map (cell p)

theorem testBit_cell (p k i : ℕ) :
    (cell p k).testBit i = (decide (i < 4) && p.testBit (4 * k + i)) := by
  rw [show cell p k = (p >>> (4 * k)) &&& (2 ^ 4 - 1) from rfl, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- A number is known by its cells. -/
theorem eq_of_cell {p q : ℕ} (h : ∀ k, cell p k = cell q k) : p = q :=
  Nat.eq_of_testBit_eq fun i => by
    have := congrArg (Nat.testBit · (i % 4)) (h (i / 4))
    simpa [testBit_cell, Nat.mod_lt, Nat.div_add_mod] using this

theorem cell_zero (k : ℕ) : cell 0 k = 0 :=
  Nat.eq_of_testBit_eq fun i => by simp [testBit_cell]

theorem cell_and (p q k : ℕ) : cell (p &&& q) k = cell p k &&& cell q k :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_cell, Nat.testBit_and]
    cases decide (i < 4) <;> simp

theorem cell_or (p q k : ℕ) : cell (p ||| q) k = cell p k ||| cell q k :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_cell, Nat.testBit_or]
    cases decide (i < 4) <;> simp

theorem cell_xor (p q k : ℕ) : cell (p ^^^ q) k = cell p k ^^^ cell q k :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [testBit_cell, Nat.testBit_xor]
    cases decide (i < 4) <;> simp

/-- A mask moved to an edge is there alone. -/
theorem cell_shift {s : ℕ} (hs : s < 16) (k j : ℕ) :
    cell (s <<< (4 * k)) j = if j = k then s else 0 := by
  have hs' : ∀ i, 4 ≤ i → s.testBit i = false := fun i hi =>
    Nat.testBit_eq_false_of_lt (hs.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) hi))
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_cell, Nat.testBit_shiftLeft]
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · by_cases hi : i < 4
    · have : ¬ 4 * k ≤ 4 * j + i := by omega
      simp [h.ne, this]
    · simp [h.ne, hi]
  · by_cases hi : i < 4
    · simp [hi]
    · simp [hi, hs' i (by omega)]
  · rw [if_neg h.ne', Nat.zero_testBit, hs' (4 * j + i - 4 * k) (by omega)]
    simp

theorem getD_unpack {k : ℕ} (hk : k < 27) (p : ℕ) : (unpack p).getD k 0 = cell p k := by
  simp [unpack, List.getD_eq_getElem?_getD, hk]

/-- Two packed numbers have the same entries. -/
def sameEntries (p q : ℕ) : Bool :=
  Nat.beq (Nat.mod p (Nat.pow 2 108)) (Nat.mod q (Nat.pow 2 108))

theorem sameEntries_iff {p q : ℕ} : sameEntries p q = true ↔ unpack p = unpack q := by
  rw [sameEntries, Nat.beq_eq]
  change p % 2 ^ 108 = q % 2 ^ 108 ↔ _
  constructor
  · intro h
    refine List.map_congr_left fun k hk => Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_cell, testBit_cell]
    cases hi : decide (i < 4)
    · rfl
    · have hk := List.mem_range.1 hk
      have hi := of_decide_eq_true hi
      have e : (p % 2 ^ 108).testBit (4 * k + i) = (q % 2 ^ 108).testBit (4 * k + i) := by rw [h]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true (by omega)] at e
      exact e
  · refine fun h => eq_of_cell fun k => Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_cell, testBit_cell, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hk : k < 27
    · have := congrArg (Nat.testBit · i) (congrArg (List.getD · k 0) h)
      simp only [getD_unpack hk, testBit_cell] at this
      cases hi : decide (i < 4)
      · rfl
      · simpa [hi] using congrArg _ this
    · have : decide (4 * k + i < 108) = false := by simp; omega
      simp [this]

theorem cell_lt (p k : ℕ) : cell p k < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 15 < 16)

/-- A packed colouring with the mask `s` put on an edge. -/
def put (p k s : ℕ) : ℕ :=
  Nat.lor (Nat.xor p (Nat.shiftLeft (cell p k) (Nat.mul 4 k))) (Nat.shiftLeft s (Nat.mul 4 k))

/-- A mask put on an edge is read there, and the others are kept. -/
theorem cell_put {p k s : ℕ} (hs : s < 16) (j : ℕ) :
    cell (put p k s) j = if j = k then s else cell p j := by
  change cell (p ^^^ cell p k <<< (4 * k) ||| s <<< (4 * k)) j = _
  rw [cell_or, cell_xor, cell_shift (cell_lt p k), cell_shift hs]
  by_cases h : j = k
  · simp [h]
  · simp [h]

/-- A mask put on an edge sets it. -/
theorem unpack_put {p k s : ℕ} (hs : s < 16) : unpack (put p k s) = (unpack p).set k s := by
  refine List.ext_getElem (by simp [unpack]) fun j h₁ h₂ => ?_
  simp only [unpack, List.getElem_map, List.getElem_range, cell_put hs, List.getElem_set, eq_comm]

/-! ### The colourings of a web -/

/-- The edges at each node, first the one with the pigments of both others. -/
def nodeTriples : List (ℕ × ℕ × ℕ) :=
  [(0, 21, 2), (22, 1, 2), (16, 3, 1), (0, 3, 17), (4, 16, 6), (23, 5, 6), (19, 7, 5), (4, 7, 18),
    (8, 17, 10), (18, 9, 10), (20, 11, 9), (8, 11, 24), (12, 20, 14), (19, 13, 14), (26, 15, 13),
    (12, 15, 25)]

/-- The pigments on an edge, each four binary places from the next. -/
def spread (p k : ℕ) : ℕ :=
  Nat.land (Nat.mul (Nat.land (Nat.shiftRight p (Nat.mul 4 k)) 7) 73) 273

/-- Every pigment of a packed colouring that comes to a node leaves it. -/
def isFlow (p v : ℕ) : Bool :=
  let t := nodeTriples.getD v (0, 0, 0)
  Nat.beq (spread p t.1) (Nat.add (spread p t.2.1) (spread p t.2.2))

/-- The pigments side by side. -/
theorem spread_eq (p k : ℕ) : spread p k =
    (if hasBit (cell p k) 0 then 1 else 0) + 16 * (if hasBit (cell p k) 1 then 1 else 0) +
      256 * if hasBit (cell p k) 2 then 1 else 0 := by
  have e : ∀ s < 8, s * 73 &&& 273 = (if hasBit s 0 then 1 else 0) +
      16 * (if hasBit s 1 then 1 else 0) + 256 * if hasBit s 2 then 1 else 0 := by decide
  have hb : ∀ a < 3, hasBit ((p >>> (4 * k)) &&& 7) a = hasBit (cell p k) a := fun a ha => by
    rw [hasBit, hasBit, Nat.testBit_and, testBit_cell, show (7 : ℕ) = 2 ^ 3 - 1 from rfl,
      Nat.testBit_two_pow_sub_one, decide_eq_true ha, decide_eq_true (by omega : a < 4),
      Nat.testBit_shiftRight, Bool.and_true, Bool.true_and]
  rw [← hb 0 (by decide), ← hb 1 (by decide), ← hb 2 (by decide)]
  exact e _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- The edges at a node by their direction. -/
theorem edgesAt_split : ∀ v < 16, let t := nodeTriples.getD v (0, 0, 0)
    ((edgesAt v).filter (target · == v) = [t.1] ∧
        (edgesAt v).filter (source · == v) = [t.2.1, t.2.2] ∨
      (edgesAt v).filter (target · == v) = [t.2.1, t.2.2] ∧
        (edgesAt v).filter (source · == v) = [t.1]) ∧
      ∀ k ∈ edgesAt v, k < 27 := by
  decide +kernel

/-- The packed check is conservation. -/
theorem conserved_unpack {v : ℕ} (hv : v < 16) (p : ℕ) :
    conserved (unpack p) v = isFlow p v := by
  obtain ⟨hs, hk⟩ := edgesAt_split v hv
  have side : ∀ (f : ℕ → ℕ) a, ((edgesAt v).filter fun k =>
      f k == v && hasBit ((unpack p).getD k 0) a) =
      ((edgesAt v).filter (f · == v)).filter fun k => hasBit (cell p k) a := fun f a => by
    rw [List.filter_filter]
    exact List.filter_congr fun k hk' => by rw [getD_unpack (hk k hk'), Bool.and_comm]
  have one : ∀ k a, (List.filter (fun k => hasBit (cell p k) a) [k]).length =
      if hasBit (cell p k) a then 1 else 0 := fun k a => by
    cases h : hasBit (cell p k) a <;> simp [h]
  have two : ∀ k l a, (List.filter (fun k => hasBit (cell p k) a) [k, l]).length =
      (if hasBit (cell p k) a then 1 else 0) + if hasBit (cell p l) a then 1 else 0 :=
    fun k l a => by
      cases h : hasBit (cell p k) a <;> cases h' : hasBit (cell p l) a <;> simp [h, h']
  rw [Bool.eq_iff_iff]
  simp only [conserved, isFlow, side, List.all_eq_true, List.mem_range, beq_iff_eq, Nat.beq_eq,
    Nat.add_eq, spread_eq]
  generalize nodeTriples.getD v (0, 0, 0) = t at hs
  have le : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have key : ∀ a, ((if hasBit (cell p t.1) a then 1 else 0) =
      (if hasBit (cell p t.2.1) a then 1 else 0) + if hasBit (cell p t.2.2) a then 1 else 0) ↔
      (List.filter (fun k => hasBit (cell p k) a) ((edgesAt v).filter (target · == v))).length =
      (List.filter (fun k => hasBit (cell p k) a) ((edgesAt v).filter (source · == v))).length :=
    fun a => by
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h', one, two]
      exact eq_comm
  simp only [← key]
  have hle := fun k a => le (hasBit (cell p k) a)
  have := hle t.1 0; have := hle t.1 1; have := hle t.1 2
  have := hle t.2.1 0; have := hle t.2.1 1; have := hle t.2.1 2
  have := hle t.2.2 0; have := hle t.2.2 1; have := hle t.2.2 2
  refine ⟨fun h => ?_, fun h a ha => ?_⟩
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
    omega
  · interval_cases a <;> omega

/-- The masks with `m` pigments. -/
def masks (m : ℕ) : List ℕ := [[0], [1, 2, 4], [3, 5, 6], [7]].getD m []

/-- The masks allowed on an edge, listed by their number of pigments. -/
def quickChoices (k t : ℕ) : List ℕ :=
  Bool.casesOn (Nat.blt 20 k && Nat.blt k 24) (masks t)
    (Bool.casesOn (Nat.beq t 1) [] ([1, 2, 4].take (Nat.sub k 20)))

/-- The masks by their number of pigments. -/
theorem masks_eq (m : ℕ) : masks m = (List.range 8).filter (size · == m) := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> rfl
  · have hs : ∀ s < 8, size s < 4 := by decide +kernel
    rw [masks, List.getD_eq_default _ _ h, eq_comm, List.filter_eq_nil_iff]
    exact fun s hs' e => by
      have := hs s (List.mem_range.1 hs')
      rw [beq_iff_eq.1 e] at this
      omega

theorem lt_of_mem_masks {m s : ℕ} (h : s ∈ masks m) : s < 8 :=
  List.mem_range.1 (List.mem_filter.1 (masks_eq m ▸ h)).1

/-- The allowed masks. -/
theorem quickChoices_eq (k t : ℕ) : quickChoices k t = choices k t := by
  rw [quickChoices]
  cases hk : Nat.blt 20 k && Nat.blt k 24
  · have hk' : ¬ (20 < k ∧ k < 24) := fun h => Bool.false_ne_true <| hk.symm.trans <|
      (Bool.and_eq_true ..).mpr ⟨(Nat.blt_eq ..).mpr h.1, (Nat.blt_eq ..).mpr h.2⟩
    rw [choices, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact masks_eq t
  · simp only [Bool.and_eq_true, Nat.blt_eq] at hk
    have hk' : k = 21 ∨ k = 22 ∨ k = 23 := by omega
    cases ht : Nat.beq t 1
    · have one : ∀ k, k = 21 ∨ k = 22 ∨ k = 23 → ∀ s ∈ if k = 21 then [1] else
          if k = 22 then [1, 2] else if k = 23 then [1, 2, 4] else List.range 8, size s = 1 := by
        rintro _ (rfl | rfl | rfl) <;> decide
      exact (List.filter_eq_nil_iff.2 fun s h e => Bool.false_ne_true <| ht.symm.trans <|
        Nat.beq_eq.mpr <| (beq_iff_eq.1 e).symm.trans (one k hk' s h)).symm
    · obtain rfl : t = 1 := Nat.beq_eq.mp ht
      rcases hk' with rfl | rfl | rfl <;> rfl

/-- The packed colourings of a packed web that extend `p` along some edges, put before `r`. -/
def extensions (w : ℕ) : List (ℕ × List ℕ) → ℕ → List ℕ → List ℕ
  | [], p, r => p :: r
  | x :: xs, p, r => foldOf (quickChoices x.1 (cell w x.1)) r fun s r =>
      numeralThen (put p x.1 s) fun q =>
        Bool.casesOn (allOf x.2 (isFlow q)) r (extensions w xs q r)

/-- The packed colourings of a packed web. -/
def quickColourings (w : ℕ) : List ℕ := extensions w order 0 []

/-- The edges and nodes in the order. -/
theorem order_bounds : ∀ x ∈ order, x.1 < 27 ∧ ∀ v ∈ x.2, v < 16 := by decide +kernel

/-- The masks allowed are small. -/
theorem lt_of_mem_choices {k t s : ℕ} (h : s ∈ choices k t) : s < 16 := by
  have h' := (List.mem_filter.1 h).1
  split at h'
  all_goals try split at h'
  all_goals try split at h'
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at h'
    omega

/-- Partial colourings extend one by one. -/
theorem foldl_extendBy (g : List ℕ) : ∀ (xs : List (ℕ × List ℕ)) (ps : List (List ℕ)),
    xs.foldl (fun ps x => extendBy g x ps) ps =
      ps.flatMap fun μ => xs.foldl (fun ps x => extendBy g x ps) [μ]
  | [], ps => by simp
  | x :: xs, ps => by
    simp only [List.foldl_cons]
    rw [foldl_extendBy g xs]
    simp only [foldl_extendBy g xs (extendBy g x [_])]
    simp only [extendBy, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The packed extensions are the extensions. -/
theorem map_extensions (w : ℕ) : ∀ (xs : List (ℕ × List ℕ)) (p : ℕ) (r : List ℕ),
    (∀ x ∈ xs, x ∈ order) → (extensions w xs p r).map unpack =
      xs.foldl (fun ps x => extendBy (unpack w) x ps) [unpack p] ++ r.map unpack
  | [], _, _, _ => rfl
  | x :: xs, p, r, h => by
    obtain ⟨hk, hv⟩ := order_bounds x (h x List.mem_cons_self)
    have ih := fun q r => map_extensions w xs q r fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons, foldl_extendBy, extensions, foldOf_eq, quickChoices_eq]
    simp only [extendBy, List.flatMap_cons, List.flatMap_nil, List.append_nil, numeralThen_eq,
      getD_unpack hk]
    have hs : ∀ s ∈ choices x.1 (cell w x.1), s < 16 := fun s => lt_of_mem_choices
    generalize choices x.1 (cell w x.1) = L at hs
    induction L with
    | nil => rfl
    | cons s L ihL =>
      have ihL := ihL fun t ht => hs t (List.mem_cons_of_mem _ ht)
      have hc : x.2.all (conserved ((unpack p).set x.1 s)) = allOf x.2 (isFlow (put p x.1 s)) := by
        rw [← unpack_put (hs s List.mem_cons_self), Bool.eq_iff_iff, allOf_iff, List.all_eq_true]
        exact forall₂_congr fun v hv' => by rw [conserved_unpack (hv v hv')]
      rw [List.foldr_cons, List.filterMap_cons, hc]
      cases allOf x.2 (isFlow (put p x.1 s))
      · exact ihL
      · simp only [if_true, List.flatMap_cons, List.append_assoc, ← ihL,
          ← unpack_put (hs s List.mem_cons_self)]
        exact ih _ _

/-- **The packed colourings are the colourings.** -/
theorem map_quickColourings (w : ℕ) :
    (quickColourings w).map unpack = colourings (unpack w) := by
  rw [quickColourings, map_extensions w order 0 [] fun _ h => h]
  exact List.append_nil _

/-! ### The coloured chains -/

/-- The mask `S` on the edges that a walk follows, or on those it goes against. -/
def along (w : List (ℕ × Bool)) (b : Bool) (S : ℕ) : ℕ :=
  foldOf w 0 fun x n =>
    Bool.casesOn (Bool.xor x.2 b) (Nat.lor (Nat.shiftLeft S (Nat.mul 4 x.1)) n) n

/-- The coloured chains of steps, packed. -/
def packedHistories : List Step → ℕ → List (List (ℕ × ℕ))
  | [], _ => [[]]
  | s :: P, p => foldOf (masks s.m) [] fun S r =>
      numeralThen (along s.walk true S) fun X => numeralThen (along s.walk false S) fun Y =>
        Bool.casesOn (Nat.beq (Nat.land p X) 0 && Nat.beq (Nat.land p Y) Y) r
          (numeralThen (Nat.xor p (Nat.lor X Y)) fun q =>
            (packedHistories P q).map ((S, q) :: ·) ++ r)

/-- The masks of a packed coloured chain. -/
def unpackChain (h : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  h.map fun x => (x.1, unpack x.2)

theorem cell_along {S : ℕ} (hS : S < 16) (b : Bool) (k : ℕ) : ∀ w : List (ℕ × Bool),
    cell (along w b S) k = if (k, b) ∈ w then S else 0
  | [] => by
    simp only [List.not_mem_nil, if_false]
    exact Nat.eq_of_testBit_eq fun i => by simp [testBit_cell, along, foldOf_eq]
  | (j, c) :: w => by
    have ih := cell_along hS b k w
    rw [along, foldOf_eq] at ih ⊢
    rw [List.foldr_cons]
    cases h : Bool.xor c b
    · obtain rfl : c = b := by simpa using h
      change cell (S <<< (4 * j) ||| _) k = _
      rw [cell_or, ih, cell_shift hS]
      by_cases hj : k = j
      · subst hj
        by_cases hm : (k, c) ∈ w <;> simp [hm]
      · simp [hj]
    · have hne : (k, b) ≠ (j, c) := fun e => by simp [(Prod.mk.inj e).2] at h
      simpa [hne] using ih

/-- The pigments can be moved as the packed masks say. -/
theorem canMove_unpack {w : List (ℕ × Bool)} (hw : ∀ x ∈ w, x.1 < 27) {S : ℕ} (hS : S < 16)
    (p : ℕ) : canMove w S (unpack p) = (Nat.beq (Nat.land p (along w true S)) 0 &&
      Nat.beq (Nat.land p (along w false S)) (along w false S)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, canMove, List.all_eq_true]
  change _ ↔ p &&& along w true S = 0 ∧ p &&& along w false S = along w false S
  constructor
  · refine fun h => ⟨eq_of_cell fun k => ?_, eq_of_cell fun k => ?_⟩ <;>
      rw [cell_and, cell_along hS] <;> split
    · next hk =>
      have := h _ hk
      rw [getD_unpack (hw _ hk)] at this
      simpa [cell_zero] using this
    · exact (Nat.and_zero _).trans (cell_zero k).symm
    · next hk =>
      have := h _ hk
      rw [getD_unpack (hw _ hk)] at this
      simpa using this
    · exact Nat.and_zero _
  · rintro ⟨h, h'⟩ ⟨k, b⟩ hk
    rw [getD_unpack (hw _ hk)]
    cases b
    · simpa [cell_and, cell_along hS, hk] using congrArg (cell · k) h'
    · simpa [cell_and, cell_along hS, hk, cell_zero] using congrArg (cell · k) h

/-- The masks after a step. -/
theorem unpack_move {w : List (ℕ × Bool)} {S : ℕ} (hS : S < 16) {p : ℕ}
    (h : canMove w S (unpack p) = true) :
    (List.range 27).map (movedMask w S (unpack p)) =
      unpack (Nat.xor p (Nat.lor (along w true S) (along w false S))) := by
  refine List.map_congr_left fun k hk => ?_
  change _ = cell (p ^^^ (_ ||| _)) k
  have hk := List.mem_range.1 hk
  rw [cell_xor, cell_or, cell_along hS, cell_along hS, movedMask, getD_unpack hk]
  have add : (k, true) ∈ w → cell p k &&& S = 0 := fun hm => by
    have := List.all_eq_true.1 h _ hm
    rw [getD_unpack hk] at this
    simpa using this
  have sub : (k, false) ∈ w → cell p k &&& S = S := fun hm => by
    have := List.all_eq_true.1 h _ hm
    rw [getD_unpack hk] at this
    simpa using this
  have or_eq : cell p k &&& S = 0 → cell p k ||| S = cell p k ^^^ S := fun e =>
    Nat.eq_of_testBit_eq fun i => by
      have := congrArg (Nat.testBit · i) e
      rw [Nat.testBit_or, Nat.testBit_xor]
      revert this
      simp only [Nat.testBit_and, Nat.zero_testBit]
      cases (cell p k).testBit i <;> cases S.testBit i <;> simp
  by_cases ht : (k, true) ∈ w <;> by_cases hf : (k, false) ∈ w <;>
    simp only [List.contains_eq_mem, ht, hf, decide_true, decide_false, if_true, if_false,
      Bool.false_eq_true, Nat.or_self, Nat.or_zero, Nat.zero_or, Nat.xor_zero, or_eq (add _)]

/-- **The packed chains are the coloured chains.** -/
theorem histories_unpack : ∀ {P : List Step}, (∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 27) → ∀ p : ℕ,
    histories P (unpack p) = (packedHistories P p).map unpackChain
  | [], _, _ => rfl
  | s :: P, hP, p => by
    have ih := histories_unpack fun t ht => hP t (List.mem_cons_of_mem s ht)
    have hw := hP s List.mem_cons_self
    have filter : ∀ (L : List ℕ) (c d : ℕ → Bool) (F : ℕ → List (List (ℕ × List ℕ))),
        (L.flatMap fun S => if c S && d S then F S else []) =
          (L.filter c).flatMap fun S => if d S then F S else [] := fun L c d F => by
      induction L with
      | nil => rfl
      | cons S L ih => cases h : c S <;> simpa [h] using ih
    rw [histories, packedHistories, foldOf_eq, filter _ fun S => size S == s.m, ← masks_eq]
    have hS : ∀ S ∈ masks s.m, S < 16 := fun S h => (lt_of_mem_masks h).trans (by decide)
    generalize masks s.m = L at hS
    induction L with
    | nil => rfl
    | cons S L ihL =>
      have hS' := hS S List.mem_cons_self
      rw [List.flatMap_cons, List.foldr_cons, ihL fun T hT => hS T (List.mem_cons_of_mem S hT)]
      simp only [numeralThen_eq, ← canMove_unpack hw hS']
      cases hm : canMove s.walk S (unpack p)
      · rfl
      · simp only [if_true, unpack_move hS' hm, ih, List.map_append, List.map_map]
        rfl

end GlFoam.BraidModel
