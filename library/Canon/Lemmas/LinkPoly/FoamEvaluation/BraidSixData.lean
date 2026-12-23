/-
The coloured chains of the six-valent program.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixProgram
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventJoins
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelClasses
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelArcs
import Canon.Lemmas.Logic.Numerals
import Canon.Lemmas.Logic.QuickDecide

/-!
# The coloured chains of the six-valent program

With three different colours the colourings of the two ends have a chain between them exactly if
they have the same lowest level, and then one.  Its arcs are listed as pairs of numbers, so that
their classes are computed, and with them the joins of the events of two roles.

* `GlFoam.BraidSix.IsLinked`, `GlFoam.BraidSix.pigments`: the chains.
* `GlFoam.BraidSix.roleMask`, `GlFoam.BraidSix.arcs`, `GlFoam.BraidSix.eqvGen_of_sameClass`: their
  arcs, found from bit masks of the roles on the levels.
* `GlFoam.joinCount`, `GlFoam.isEventJoin_of_joinCount`: joins by computation.
* `GlFoam.BraidSix.parity`, `GlFoam.BraidSix.exponent`: the signs and exponents of two roles.
-/

namespace GlFoam

/-- The number of pairs with the down first when neighbours in relation are removed, innermost
first, the events already read being kept backwards. -/
def joinCount {α : Type*} (r : α → α → Bool) :
    List (Bool × α) → List (Bool × α) → Option ℤ
  | [], [] => some 0
  | [], _ :: _ => none
  | x :: L, [] => joinCount r L [x]
  | x :: L, y :: S =>
    if x.1 != y.1 && r y.2 x.2 then (joinCount r L S).map (· + if y.1 then 0 else 1)
    else joinCount r L (x :: y :: S)

/-- Computed joins are joins. -/
theorem isEventJoin_of_joinCount {α : Type*} {r : α → α → Bool} {J : α → α → Prop}
    (hr : ∀ x y, r x y → J x y) : ∀ (L S : List (Bool × α)) {e : ℤ},
      joinCount r L S = some e → IsEventJoin J (S.reverse ++ L) e
  | [], [], _, h => by
    obtain rfl := Option.some_injective _ h
    exact .nil
  | [], _ :: _, _, h => by simp [joinCount] at h
  | x :: L, [], _, h => by simpa using isEventJoin_of_joinCount hr L [x] h
  | x :: L, y :: S, e, h => by
    rw [joinCount] at h
    by_cases hxy : (x.1 != y.1 && r y.2 x.2) = true
    · rw [if_pos hxy] at h
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Bool.and_eq_true, bne_iff_ne] at hxy
      obtain ⟨b, y⟩ := y
      obtain ⟨b', x⟩ := x
      obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      simpa using (isEventJoin_of_joinCount hr L S hf).pair b y x (hr _ _ hxy.2)
    · rw [if_neg hxy] at h
      simpa using isEventJoin_of_joinCount hr L (x :: y :: S) h

namespace BraidSix

open LocalStep ChainStep Vinyl Numerals
attribute [local instance 5000] QuickDecide.forallBool QuickDecide.forallFin
  QuickDecide.forallFunSucc QuickDecide.forallFunZero QuickDecide.forallMem

/-- The two ends have the same lowest level. -/
def IsLinked (back : Bool) (e e' : Fin 3 → Bool) : Prop :=
  levelAt back e 4 = levelAt (!back) e' 4

instance (back : Bool) (e e' : Fin 3 → Bool) : Decidable (IsLinked back e e') :=
  inferInstanceAs (Decidable (_ = _))

/-- The pigments of the walks of the way there. -/
def forthPigments (s t : Fin 3 → Bool) : List (Fin 3) :=
  [if s 0 then 1 else 0, levelAt false s 3 1, levelAt false s 3 2, 0, if t 0 then 1 else 2]

/-- The pigments of the walks. -/
def pigments (back : Bool) (e e' : Fin 3 → Bool) : List (Fin 3) :=
  if back then (forthPigments e' e).reverse else forthPigments e e'

/-- The roles on the pieces at the levels of the chain. -/
def chainTable (back : Bool) (e e' : Fin 3 → Bool) : ℕ → Fin 4 → Fin 8 → Finset (Fin 3) :=
  colourAt (program back) (pigments back e e') (table back e)

/-- Two roles part at an anchor of a level of the chain. -/
def IsChainPoint (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) (l : ℕ) (v : Anchor (Fin 4)) :
    Prop :=
  IsPartedAnchor (chainTable back e e' l) i j v

/-- Two roles part along a step of the chain. -/
def IsChainSide (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) (l : ℕ)
    (v w : Anchor (Fin 4)) : Prop :=
  ∃ s ∈ (program back)[l]?, ∃ a ∈ (pigments back e e')[l]?,
    IsJoinedAnchors next s.walk a (chainTable back e e' l) (chainTable back e e' (l + 1)) i j v w

/-- The number of an anchor on a level. -/
def code (x : Anchor (Fin 4) × ℕ) : ℕ :=
  32 * x.2 + 8 * (x.1.1.1 : ℕ) + (x.1.1.2 : ℕ)

/-- The anchors. -/
def anchors : List (Anchor (Fin 4)) :=
  ((List.finRange 4).flatMap fun x => (List.finRange 8).map fun k => (x, k)).filterMap fun v =>
    if h : v.2 ≠ 2 ∧ v.2 ≠ 3 then some ⟨v, h⟩ else none

/-- The lists of pigments that can be moved round some walks. -/
def movable : List (ChainStep (Fin 4)) → (Fin 4 → Fin 8 → Finset (Fin 3)) → List (List (Fin 3))
  | [], _ => [[]]
  | s :: P, T => (List.finRange 3).flatMap fun a =>
    if CanShift s.walk a T then (movable P (shiftTable s.walk a T)).map (a :: ·) else []

/-- The place of a piece in a mask. -/
def slot (c : Fin 4) (k : Fin 8) : ℕ :=
  8 * (c : ℕ) + k

/-- A set of pieces as a mask. -/
def slotMask (p : Fin 4 → Fin 8 → Bool) : ℕ :=
  Nat.ofBits fun n : Fin 32 => p ⟨n / 8, by omega⟩ ⟨n % 8, by omega⟩

/-- The mask of a role after its pigment moves round a walk. -/
def moveMask (L : List (LocalStep (Fin 4))) (m : ℕ) : ℕ :=
  numeralThen (m ||| slotMask fun c k => flow L c k == 1) fun m =>
    m ^^^ (m &&& slotMask fun c k => flow L c k == -1)

/-- The mask of a role at a level of a program. -/
def maskAt (x : Fin 3) : List (ChainStep (Fin 4)) → List (Fin 3) → ℕ → ℕ → ℕ
  | s :: P, a :: A, m, l + 1 =>
    numeralThen (if a = x then moveMask s.walk m else m) fun m => maskAt x P A m l
  | _, _, m, _ => m

/-- The mask of a role at a level of the chain. -/
def roleMask (back : Bool) (e e' : Fin 3 → Bool) (x : Fin 3) (l : ℕ) : ℕ :=
  maskAt x (program back) (pigments back e e')
    (slotMask fun c k => decide (x ∈ table back e c k)) l

/-- Two masks part at the inner point of an anchor. -/
def partsAt (M M' : ℕ) (v : Anchor (Fin 4)) : Bool :=
  let w := 2 ^ slot v.1.1 (innerPieces v.1.2 0) ||| 2 ^ slot v.1.1 (innerPieces v.1.2 1) |||
    2 ^ slot v.1.1 (innerPieces v.1.2 2)
  decide (4 ≤ v.1.2) && M &&& (M ^^^ M') &&& w != 0 && M' &&& (M' ^^^ M) &&& w != 0

/-- A piece before and after a step, and the pigment, tell the first role from the second. -/
def tellsApart (M M' N N' n : ℕ) (a : Bool) : Bool :=
  M.testBit n && !M'.testBit n || N.testBit n && !N'.testBit n || a

/-- The arcs of two roles in the chain as pairs of numbers. -/
def arcs (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : List (ℕ × ℕ) :=
  (List.range 5).flatMap fun l =>
    numeralThen (roleMask back e e' i l) fun M => numeralThen (roleMask back e e' j l) fun M' =>
    numeralThen (roleMask back e e' i (l + 1)) fun N =>
    numeralThen (roleMask back e e' j (l + 1)) fun N' =>
    anchors.flatMap (fun v =>
      (if partsAt M M' v then [(code (v, 2 * l), code (v, 2 * l + 1))] else []) ++
        if partsAt N N' v then [(code (v, 2 * l + 1), code (v, 2 * l + 2))] else []) ++
    match (program back)[l]?, (pigments back e e')[l]? with
    | some s, some a =>
      (s.walk.filter fun t =>
        let n := slot t.crossing t.piece
        tellsApart M M' N N' n (a == i && a != j) &&
          tellsApart M' M N' N n (a == j && a != i)).map fun t =>
          (code (⟨startNode next t, startNode_mem next t⟩, 2 * l + 1),
            code (⟨startNode next t.flip, startNode_mem next t.flip⟩, 2 * l + 1))
    | _, _ => []

/-- The letters of an end, labelled with their crossings. -/
def labelled (top : Bool) : List (ℕ × Fin 4) :=
  ((List.finRange 4).filter fun c => wideAt top c).map fun c => ((position c : ℕ), c)

/-- The events of two roles at an end. -/
def events (top : Bool) (e : Fin 3 → Bool) (i j : Fin 3) : List (Bool × Fin 4 × Bool) :=
  rankEvents i j 0 (labelled top) id (List.ofFn e)

/-- The anchor of an event. -/
def eventAnchor (x : Fin 4 × Bool) : Anchor (Fin 4) :=
  ⟨(x.1, if x.2 then 7 else 4), by cases x.2 <;> simp⟩

/-- The events of both ends in one list, on the levels of the chain. -/
def eventList (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) :
    List (Bool × Anchor (Fin 4) × ℕ) :=
  (events (!back) e' i j).map (fun x => (x.1, eventAnchor x.2, 10)) ++
    turnEvents ((events back e i j).map fun x => (x.1, eventAnchor x.2, 0))

/-- Two numbers are in one class. -/
def sameClass (cs : List ℕ) (x y : ℕ) : Bool :=
  x == y || cs.any fun c => c.testBit x && c.testBit y

/-- The pairs with the down first, when the events of two roles are joined in given classes. -/
def joinsIn (cs : List ℕ) (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : Option ℤ :=
  joinCount (fun x y => sameClass cs (code x) (code y)) (eventList back e e' i j) []

/-- The pairs with the down first, when the events are joined along the arcs. -/
def downFirst (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : Option ℤ :=
  joinsIn (BraidModel.classes (arcs back e e' i j)) back e e' i j

/-- The sign exponent of two roles: the pairs with the down first and the downs below. -/
def parity (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : ℤ :=
  ((downFirst back e e' i j).getD 0 +
    (eventPoints false (events back e i j)).length) % 2

/-- The change of the surfaces of two roles, halved. -/
def exponent (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : ℤ :=
  (biSum (program back) (pigments back e e') (table back e) i j / 2 -
    (pairLetters i j ((labelled (!back)).map Prod.fst) id (List.ofFn e') : ℤ) +
      pairLetters i j ((labelled back).map Prod.fst) id (List.ofFn e)) / 2

/-- Every arc leads to one of the two planes. -/
def exitsOut (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) : Bool :=
  let outer := (BraidModel.classes (arcs back e e' i j)).filter fun c =>
    anchors.any fun v => c.testBit (code (v, 0)) || c.testBit (code (v, 10))
  (arcs back e e' i j).all fun x => outer.any fun c => c.testBit x.1

/-- Two colours are different at the thick edges of an end. -/
def IsValid (top : Bool) (g : Fin 3 → Fin 2) (e : Fin 3 → Bool) : Prop :=
  ∀ c : Fin 4, wideAt top c = true → g (levelAt top e c (position c).castSucc) ≠
    g (levelAt top e c (position c).succ)

instance (top : Bool) (g : Fin 3 → Fin 2) (e : Fin 3 → Bool) : Decidable (IsValid top g e) := by
  unfold IsValid
  infer_instance

/-- The pair of roles round the closed circle of the two straight choices. -/
def IsExceptional (e e' : Fin 3 → Bool) (i j : Fin 3) : Prop :=
  (∀ k, e k = false) ∧ (∀ k, e' k = false) ∧ i ≠ 1 ∧ j ≠ 1

instance (e e' : Fin 3 → Bool) (i j : Fin 3) : Decidable (IsExceptional e e' i j) := by
  unfold IsExceptional
  infer_instance

/-- The expected sign exponent and exponent of two roles. -/
def factor (back : Bool) (e : Fin 3 → Bool) (i j : Fin 3) : ℤ × ℤ :=
  if e 1 then (0, 0)
  else match (i : ℕ), (j : ℕ), e 0, back with
    | 0, 1, false, false => (0, 1)
    | 0, 2, false, false => (0, -1)
    | 0, 1, true, false => (1, 1)
    | 1, 2, true, false => (0, -1)
    | 1, 2, false, true => (0, 1)
    | 0, 2, false, true => (0, -1)
    | 1, 2, true, true => (1, 1)
    | 0, 1, true, true => (0, -1)
    | _, _, _, _ => (0, 0)

variable {back : Bool} {e e' : Fin 3 → Bool} {i j : Fin 3}

/-- **The chains exist.** -/
theorem canShiftAll_pigments : ∀ back e e', IsLinked back e e' →
    CanShiftAll (program back) (pigments back e e') (table back e) ∧
      ∀ c k, chainTable back e e' 5 c k = table (!back) e' c k := by
  decide +kernel

/-- The pigments that can be moved round the walks are listed. -/
theorem mem_movable : ∀ (P : List (ChainStep (Fin 4))) (A : List (Fin 3))
    (T : Fin 4 → Fin 8 → Finset (Fin 3)), CanShiftAll P A T → A ∈ movable P T
  | [], [], _, _ => List.mem_singleton_self _
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | s :: P, a :: A, T, ⟨h, h'⟩ => List.mem_flatMap.2 ⟨a, List.mem_finRange a, by
    rw [if_pos h]
    exact List.mem_map.2 ⟨A, mem_movable P A _ h', rfl⟩⟩

/-- The listed pigments are those of the chains. -/
theorem eq_pigments_of_movable : ∀ back e, ∀ A ∈ movable (program back) (table back e), ∀ e',
    (∀ c k, colourAt (program back) A (table back e) 5 c k = table (!back) e' c k) →
      IsLinked back e e' ∧ A = pigments back e e' := by
  decide +kernel

/-- **There are no other chains.** -/
theorem eq_pigments (back : Bool) (e : Fin 3 → Bool) (v : Fin 5 → Fin 3)
    (h : CanShiftAll (program back) (List.ofFn v) (table back e)) (e' : Fin 3 → Bool)
    (he : ∀ c k, colourAt (program back) (List.ofFn v) (table back e) 5 c k =
      table (!back) e' c k) :
    IsLinked back e e' ∧ List.ofFn v = pigments back e e' :=
  eq_pigments_of_movable back e _ (mem_movable _ _ _ h) e' he

/-- With two colours the first walk cannot move a pigment. -/
theorem not_canShift_of_two : ∀ back (g : Fin 3 → Fin 2) e, IsValid back g e → ∀ a : Fin 2,
    ∀ s ∈ (program back).head?, ¬ CanShift s.walk a fun c k => (table back e c k).image g := by
  decide +kernel

/-- With two colours the straight choices alone have the same levels at the ends. -/
theorem straight_of_two : ∀ back (g : Fin 3 → Fin 2) e e', IsValid back g e →
    IsValid (!back) g e' → (∀ q, g (levelAt back e 4 q) = g (levelAt (!back) e' 4 q)) →
      (∀ k, e k = false) ∧ (∀ k, e' k = false) ∧ g 0 = g 2 := by
  decide +kernel

/-- The tables tell the choices. -/
theorem table_injective : ∀ top e e', (∀ c k, table top e c k = table top e' c k) → e = e' := by
  decide +kernel

/-- One pigment has no surfaces. -/
theorem monoSum_eq_zero : ∀ back e e', IsLinked back e e' → ∀ i,
    monoSum (program back) (pigments back e e') (table back e) i = 0 := by
  decide +kernel

/-- The surfaces of two roles against their letters. -/
theorem biSum_eq : ∀ back e e', IsLinked back e e' → ∀ i j, i ≠ j →
    biSum (program back) (pigments back e e') (table back e) i j -
      2 * (pairLetters i j ((labelled (!back)).map Prod.fst) id (List.ofFn e') : ℤ) +
        2 * (pairLetters i j ((labelled back).map Prod.fst) id (List.ofFn e) : ℤ) =
      4 * exponent back e e' i j := by
  decide +kernel

/-- The exponents of the three pairs cancel. -/
theorem sum_exponent : ∀ back e e', IsLinked back e e' →
    exponent back e e' 0 1 + exponent back e e' 0 2 + exponent back e e' 1 2 = 0 ∧
      ∀ i j, exponent back e e' i j = exponent back e e' j i := by
  have h : ∀ back e e', IsLinked back e e' →
      exponent back e e' 0 1 + exponent back e e' 0 2 + exponent back e e' 1 2 = 0 ∧
        ∀ i j, i < j → exponent back e e' i j = exponent back e e' j i := by
    decide +kernel
  refine fun back e e' he => ⟨(h back e e' he).1, fun i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  exacts [(h back e e' he).2 i j hij, rfl, ((h back e e' he).2 j i hij).symm]

/-- The arcs of two roles do not depend on their order. -/
theorem arcs_comm (back : Bool) (e e' : Fin 3 → Bool) (i j : Fin 3) :
    arcs back e e' i j = arcs back e e' j i := by
  have h : ∀ M M' v, partsAt M M' v = partsAt M' M v := fun M M' v => by
    simp [partsAt, Bool.and_right_comm]
  unfold arcs
  refine List.flatMap_congr fun l _ => ?_
  simp only [numeralThen_eq, h]
  congr 1
  split <;> simp [Bool.and_comm]

set_option synthInstance.maxSize 256 in
/-- The signs and exponents of two roles in order, the arcs being found once for both orders. -/
theorem parity_exponent_of_lt : ∀ back e e', IsLinked back e e' → ∀ i j, i < j →
    exponent back e e' i j = (factor back e i j).2 ∧
      (¬ IsExceptional e e' i j → (downFirst back e e' i j).isSome ∧
        (joinsIn (BraidModel.classes (arcs back e e' i j)) back e e' j i).isSome ∧
        exitsOut back e e' i j = true ∧ parity back e e' i j = (factor back e i j).1 ∧
        Even (parity back e e' i j +
          ((joinsIn (BraidModel.classes (arcs back e e' i j)) back e e' j i).getD 0 +
            (eventPoints false (events back e j i)).length) % 2 + exponent back e e' i j)) := by
  decide +kernel

/-- **The signs and exponents.** -/
theorem parity_exponent (back : Bool) (e e' : Fin 3 → Bool) (h : IsLinked back e e') (i j : Fin 3)
    (hij : i ≠ j) :
    exponent back e e' i j = (if i < j then factor back e i j else factor back e j i).2 ∧
      (¬ IsExceptional e e' i j → (downFirst back e e' i j).isSome ∧
        exitsOut back e e' i j = true ∧
        (i < j → parity back e e' i j = (factor back e i j).1) ∧
        Even (parity back e e' i j + parity back e e' j i + exponent back e e' i j)) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨hx, hp⟩ := parity_exponent_of_lt back e e' h i j hlt
    refine ⟨by rw [if_pos hlt, hx], fun hex => ?_⟩
    obtain ⟨h₁, -, h₂, h₃, h₄⟩ := hp hex
    exact ⟨h₁, h₂, fun _ => h₃, by simpa only [parity, downFirst, arcs_comm back e e' j i] using h₄⟩
  · obtain ⟨hx, hp⟩ := parity_exponent_of_lt back e e' h j i hlt
    have hc := (sum_exponent back e e' h).2 i j
    refine ⟨by rw [if_neg hlt.not_gt, hc, hx], fun hex => ?_⟩
    obtain ⟨-, h₁, h₂, -, h₄⟩ := hp fun he => hex ⟨he.1, he.2.1, he.2.2.2, he.2.2.1⟩
    refine ⟨by rwa [downFirst, arcs_comm], by rwa [exitsOut, arcs_comm], fun h' => absurd hlt
      h'.not_gt, ?_⟩
    rw [hc, add_comm (parity back e e' i j)]
    simpa only [parity, downFirst, arcs_comm back e e' i j] using h₄

/-- An anchor is listed. -/
theorem mem_anchors (v : Anchor (Fin 4)) : v ∈ anchors :=
  List.mem_filterMap.2 ⟨v.1, List.mem_flatMap.2 ⟨v.1.1, List.mem_finRange _,
    List.mem_map.2 ⟨v.1.2, List.mem_finRange _, rfl⟩⟩, dif_pos v.2⟩

/-- Different anchors on levels have different numbers. -/
theorem code_injective : Function.Injective code := by
  rintro ⟨⟨⟨x, k⟩, h⟩, n⟩ ⟨⟨⟨x', k'⟩, h'⟩, n'⟩ e
  have := x.isLt
  have := x'.isLt
  have := k.isLt
  have := k'.isLt
  simp only [code] at e
  obtain rfl : n = n' := by omega
  obtain rfl : x = x' := Fin.ext (by omega)
  obtain rfl : k = k' := Fin.ext (by omega)
  rfl

/-- A mask of a set of pieces has their places. -/
theorem testBit_slotMask (p : Fin 4 → Fin 8 → Bool) (c : Fin 4) (k : Fin 8) :
    (slotMask p).testBit (slot c k) = p c k := by
  have := c.isLt
  have := k.isLt
  rw [slotMask, Nat.testBit_ofBits_lt _ _ (by simp only [slot]; omega)]
  congr 1 <;> exact Fin.ext (by simp only [slot]; omega)

/-- Moving masks follows the tables. -/
theorem testBit_maskAt {x : Fin 3} {c : Fin 4} {k : Fin 8} :
    ∀ (P : List (ChainStep (Fin 4))) (A : List (Fin 3)) (T : Fin 4 → Fin 8 → Finset (Fin 3))
      (m l : ℕ), (∀ c k, m.testBit (slot c k) = decide (x ∈ T c k)) →
      (maskAt x P A m l).testBit (slot c k) = decide (x ∈ colourAt P A T l c k)
  | [], _, _, _, _, h => h c k
  | _ :: _, [], _, _, _, h => h c k
  | _ :: _, _ :: _, _, _, 0, h => h c k
  | s :: P, a :: A, T, m, l + 1, h => by
    rw [maskAt, numeralThen_eq, colourAt]
    refine testBit_maskAt P A _ _ l fun c k => ?_
    by_cases ha : a = x
    · subst ha
      rw [if_pos rfl]
      rcases flow_cases s.walk c k with hf | hf | hf <;>
        simp [moveMask, shiftTable, testBit_slotMask, hf, h]
    · rw [if_neg ha, h, shiftTable]
      split_ifs <;> simp [Ne.symm ha]

/-- The masks are those of the roles on the levels. -/
theorem testBit_roleMask (back : Bool) (e e' : Fin 3 → Bool) (x : Fin 3) (l : ℕ) (c : Fin 4)
    (k : Fin 8) : (roleMask back e e' x l).testBit (slot c k) =
      decide (x ∈ chainTable back e e' l c k) :=
  testBit_maskAt _ _ _ _ _ fun c k => testBit_slotMask _ c k

/-- The masks part where the roles do. -/
theorem partsAt_roleMask (l : ℕ) (v : Anchor (Fin 4)) :
    partsAt (roleMask back e e' i l) (roleMask back e e' j l) v = true ↔
      IsChainPoint back e e' i j l v := by
  let f := fun n : Fin 3 => slot v.1.1 (innerPieces v.1.2 n)
  have key : ∀ M M' : ℕ,
      (M &&& (M ^^^ M') &&& (2 ^ f 0 ||| 2 ^ f 1 ||| 2 ^ f 2) != 0) = true ↔
        ∃ n, M.testBit (f n) ∧ ¬M'.testBit (f n) := fun M M' => by
    rw [bne_iff_ne, ne_eq]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero h
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hn
      obtain ⟨⟨h₁, h₂⟩, (rfl | rfl) | rfl⟩ := hn <;> exact ⟨_, h₁, by simpa [h₁] using h₂⟩
    · rintro ⟨n, h₁, h₂⟩ h
      have hn : (2 ^ f 0 ||| 2 ^ f 1 ||| 2 ^ f 2).testBit (f n) = true := by
        fin_cases n <;> simp
      simpa [h₁, h₂, hn] using congrArg (Nat.testBit · (f n)) h
  simp only [partsAt, Bool.and_eq_true, decide_eq_true_eq, key, f, testBit_roleMask]
  simp [IsChainPoint, IsPartedAnchor, PartedList, and_assoc, Fin.exists_fin_succ]

/-- The masks tell the parting steps. -/
theorem tellsApart_roleMask (l : ℕ) (t : LocalStep (Fin 4)) (a : Fin 3) :
    (tellsApart (roleMask back e e' i l) (roleMask back e e' j l) (roleMask back e e' i (l + 1))
        (roleMask back e e' j (l + 1)) (slot t.crossing t.piece) (a == i && a != j) &&
      tellsApart (roleMask back e e' j l) (roleMask back e e' i l) (roleMask back e e' j (l + 1))
        (roleMask back e e' i (l + 1)) (slot t.crossing t.piece) (a == j && a != i)) = true ↔
      PartedList [chainTable back e e' l t.crossing t.piece,
        chainTable back e e' (l + 1) t.crossing t.piece, {a}] i j := by
  simp [tellsApart, PartedList, testBit_roleMask, eq_comm (b := a), or_assoc]

/-- The listed arcs are those on the levels. -/
theorem mem_arcs (x y : ℕ) : (x, y) ∈ arcs back e e' i j ↔
    ∃ a b, SlabFoam.LevelArc (IsChainPoint back e e' i j) (IsChainSide back e e' i j) 5 a b ∧
      code a = x ∧ code b = y := by
  simp only [arcs, numeralThen_eq, List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨l, hl, ⟨v, -, h | h⟩ | h⟩
    · split_ifs at h with hv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
        exact ⟨_, _, .lower l v hl ((partsAt_roleMask l v).1 hv), rfl, rfl⟩
      · simp at h
    · split_ifs at h with hv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
        exact ⟨_, _, .upper l v hl ((partsAt_roleMask (l + 1) v).1 hv), rfl, rfl⟩
      · simp at h
    · split at h
      · next s a hs ha =>
        obtain ⟨t, ht, e⟩ := List.mem_map.1 h
        obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨_, _, .side l _ _ hl
          ⟨s, hs, a, ha, t, ht, (tellsApart_roleMask l t a).1 hp, rfl, rfl⟩, rfl, rfl⟩
      · simp at h
  · rintro ⟨_, _, h, rfl, rfl⟩
    cases h with
    | lower l v hl h =>
      exact ⟨l, hl, .inl ⟨v, mem_anchors v, .inl (by
        rw [if_pos ((partsAt_roleMask _ v).2 h)]
        exact List.mem_singleton_self _)⟩⟩
    | upper l v hl h =>
      exact ⟨l, hl, .inl ⟨v, mem_anchors v, .inr (by
        rw [if_pos ((partsAt_roleMask _ v).2 h)]
        exact List.mem_singleton_self _)⟩⟩
    | side l v w hl h =>
      obtain ⟨s, hs, a, ha, t, ht, hp, hv, hw⟩ := h
      refine ⟨l, hl, .inr ?_⟩
      rw [show (program back)[l]? = some s from hs,
        show (pigments back e e')[l]? = some a from ha]
      obtain rfl : (⟨startNode next t, startNode_mem next t⟩ : Anchor _) = v := Subtype.ext hv
      obtain rfl : (⟨startNode next t.flip, startNode_mem next t.flip⟩ : Anchor _) = w :=
        Subtype.ext hw
      exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, (tellsApart_roleMask l t a).2 hp⟩, rfl⟩

/-- Anchors in one class are joined by arcs. -/
theorem eqvGen_of_sameClass {a b : Anchor (Fin 4) × ℕ}
    (h : sameClass (BraidModel.classes (arcs back e e' i j)) (code a) (code b) = true) :
    Relation.EqvGen
      (SlabFoam.LevelArc (IsChainPoint back e e' i j) (IsChainSide back e e' i j) 5) a b := by
  have h' : code a = code b ∨
      Relation.EqvGen (fun x y => (x, y) ∈ arcs back e e' i j) (code a) (code b) := by
    simp only [sameClass, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    exact h.imp_right fun ⟨c, hc, ha, hb⟩ =>
      (BraidModel.classes_iff _).1 _ _ ⟨c, hc, ha, hb⟩
  rcases h' with h' | h'
  · rw [code_injective h']
    exact .refl _
  · rw [show (fun x y => (x, y) ∈ arcs back e e' i j) = Relation.Map (SlabFoam.LevelArc
      (IsChainPoint back e e' i j) (IsChainSide back e e' i j) 5) code code from
      funext fun x => funext fun y => propext (mem_arcs x y)] at h'
    rcases SlabFoam.eqvGen_map (s := Set.univ) (fun _ _ _ => ⟨trivial, trivial⟩)
      code_injective.injOn h' with e | ⟨a', -, b', -, ea, eb, h⟩
    · rw [code_injective e]
      exact .refl _
    · rwa [code_injective ea, code_injective eb]

/-- Computed exits lead out. -/
theorem leadsOut_of_exitsOut (h : exitsOut back e e' i j = true) :
    SlabFoam.LeadsOut (IsChainPoint back e e' i j) (IsChainSide back e e' i j) 4 := by
  intro a b hab
  simp only [exitsOut, List.all_eq_true, List.any_eq_true, List.mem_filter,
    Bool.or_eq_true] at h
  obtain ⟨c, ⟨hc, v, -, hv⟩, ha⟩ := h (code a, code b) ((mem_arcs _ _).2 ⟨a, b, hab, rfl, rfl⟩)
  have same : ∀ n, c.testBit n = true →
      sameClass (BraidModel.classes (arcs back e e' i j)) (code a) n = true := fun n hn => by
    simp only [sameClass, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    exact .inr ⟨c, hc, ha, hn⟩
  rcases hv with hv | hv
  exacts [⟨v, false, eqvGen_of_sameClass (same _ hv)⟩, ⟨v, true, eqvGen_of_sameClass (same _ hv)⟩]

/-- **The events of two roles are joined.** -/
theorem isEventJoin_eventList {n : ℤ} (h : downFirst back e e' i j = some n) :
    IsEventJoin (Relation.EqvGen
        (SlabFoam.LevelArc (IsChainPoint back e e' i j) (IsChainSide back e e' i j) 5))
      (eventList back e e' i j) n := by
  simpa using isEventJoin_of_joinCount (fun _ _ h => eqvGen_of_sameClass h) _ [] h

end BraidSix

end GlFoam
