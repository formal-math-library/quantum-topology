/-
Chords in the hexagons of a splitting vertex, and the walks along them.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk
import Mathlib.Data.Prod.Lex

/-!
# Chords at a splitting vertex

Round a splitting vertex each sheet has a hexagon, with sides the middles of the three legs and the
three corners. The points on the boundary are ranked counterclockwise from just after the middle
of the root; the gap of the word of the legs at a point decreases with the rank. An end that runs
along a chord makes a walk: as a morphism it is one move between the gaps of the two points, and
its twist is that of a turn round the root when the chord passes the middle of the root.

A visit is a sequence of chords, each of which starts at the point where the last one ended.

## Main definitions

* `FusionTheory.SplittingVertex.Stop`: a point on the boundary of a hexagon, with its `rank` and
  its position `pos`.
* `FusionTheory.SplittingVertex.Chord`: a chord in a sheet, with its walk.
* `FusionTheory.SplittingVertex.Visit`: chords end to end, with their walk.

## Main results

* `FusionTheory.SplittingVertex.gap_pos_le`: the gap decreases with the rank.
* `FusionTheory.SplittingVertex.Chord.walk_hom`, `FusionTheory.SplittingVertex.Chord.walk_phase`:
  the move and the twist of a chord.
* `FusionTheory.SplittingVertex.Visit.walk_hom`, `FusionTheory.SplittingVertex.Visit.walk_phase`:
  those of a visit.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

namespace SplittingVertex

/-! ### Walks along lists of steps -/

/-- Steps that follow each other from a position to a position. -/
def IsPath : Pos → Pos → List Step → Prop
  | P, Q, [] => P = Q
  | P, Q, st :: l => P = st.src ∧ IsPath st.tgt Q l

/-- The walk along steps that follow each other. -/
def Walk.ofSteps : ∀ {P Q : Pos} (l : List Step), IsPath P Q l → Walk P Q
  | P, _, [], rfl => .nil P
  | _, _, st :: l, ⟨rfl, h⟩ => .cons st (Walk.ofSteps l h)

/-- The steps of a walk. -/
def Walk.steps : ∀ {P Q : Pos}, Walk P Q → List Step
  | _, _, .nil _ => []
  | _, _, .cons st w => st :: w.steps

/-- The walk along a list of steps has that list as its steps. -/
@[simp]
theorem Walk.steps_ofSteps : ∀ {P Q : Pos} (l : List Step) (h : IsPath P Q l),
    (Walk.ofSteps l h).steps = l
  | _, _, [], rfl => rfl
  | _, _, st :: l, ⟨rfl, h⟩ => congrArg (st :: ·) (Walk.steps_ofSteps l h)

/-- The twist of a walk is the product of the twists of its steps. -/
theorem Walk.phase_eq_prod (s : M) :
    ∀ {P Q : Pos} (w : Walk P Q), w.phase B s = (w.steps.map (Step.phase B s)).prod
  | _, _, .nil _ => rfl
  | _, _, .cons st w => by simp [Walk.phase, Walk.steps, w.phase_eq_prod s]

/-- A slide stays in its gap. -/
theorem Step.gap_slide (l : Leg) : gap (Step.slide l).src = gap (Step.slide l).tgt := by
  cases l <;> rfl

/-- A walk that swings in one sheet only is a move in this sheet. -/
theorem Walk.hom_eq_move (o : Bool) (S : T.Obj) (a b : M) :
    ∀ {P Q : Pos} (w : Walk P Q), (∀ l o' back, Step.swing l o' back ∈ w.steps → o' = o) →
      w.hom B S a b = move B o S a b (gap P) (gap Q)
  | _, _, .nil P, _ => (move_self B o S a b (gap P)).symm
  | _, _, .cons st w, h => by
    rw [Walk.hom, w.hom_eq_move o S a b fun l o' back hm => h l o' back (List.mem_cons_of_mem _ hm)]
    cases st with
    | slide l => rw [Step.gap_slide, move_self, Iso.refl_trans]
    | swing l o' back =>
      obtain rfl := h l o' back List.mem_cons_self
      exact move_trans B o' S a b _ _ _

/-- Walks that follow each other. -/
def Walk.append : ∀ {P Q R : Pos}, Walk P Q → Walk Q R → Walk P R
  | _, _, _, .nil _, w' => w'
  | _, _, _, .cons st w, w' => .cons st (w.append w')

/-- The steps of a joined walk are those of the first followed by those of the second. -/
theorem Walk.steps_append : ∀ {P Q R : Pos} (w : Walk P Q) (w' : Walk Q R),
    (w.append w').steps = w.steps ++ w'.steps
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons st w, w' => congrArg (st :: ·) (w.steps_append w')

/-- The moves of a joined walk are the composite of the moves of the two walks. -/
theorem Walk.hom_append (S : T.Obj) (a b : M) : ∀ {P Q R : Pos} (w : Walk P Q) (w' : Walk Q R),
    (w.append w').hom B S a b = w.hom B S a b ≪≫ w'.hom B S a b
  | _, _, _, .nil _, _ => (Iso.refl_trans _).symm
  | _, _, _, .cons st w, w' => by
    simp [Walk.append, Walk.hom, w.hom_append S a b w', Iso.trans_assoc]

/-- The twist of a joined walk is the product of the two twists. -/
theorem Walk.phase_append (s : M) : ∀ {P Q R : Pos} (w : Walk P Q) (w' : Walk Q R),
    (w.append w').phase B s = w.phase B s * w'.phase B s
  | _, _, _, .nil _, _ => (one_mul _).symm
  | _, _, _, .cons st w, w' => by simp [Walk.append, Walk.phase, w.phase_append s w', mul_assoc]

/-! ### Points and chords -/

/-- The next leg counterclockwise. -/
def Leg.next : Leg → Leg
  | .root => .snd
  | .snd => .fst
  | .fst => .root

/-- A point on the boundary of a hexagon: on the middle of a leg or on the corner after it, with
its index on this side, counted counterclockwise. -/
structure Stop : Type where
  /-- The leg of the side. -/
  leg : Leg
  /-- Whether the side is the corner after the leg. -/
  corner : Bool
  /-- The index on the side. -/
  index : ℕ
  deriving DecidableEq

/-- The number of the side of a point, counterclockwise from just after the middle of the root. -/
def Stop.side : Stop → ℕ
  | ⟨.root, true, _⟩ => 0
  | ⟨.snd, false, _⟩ => 1
  | ⟨.snd, true, _⟩ => 2
  | ⟨.fst, false, _⟩ => 3
  | ⟨.fst, true, _⟩ => 4
  | ⟨.root, false, _⟩ => 5

/-- The rank of a point, counterclockwise from just after the middle of the root. -/
def Stop.rank (x : Stop) : ℕ ×ₗ ℕ := toLex (x.side, x.index)

/-- A point is determined by its rank. -/
theorem Stop.rank_injective : Function.Injective Stop.rank := by
  intro x y h
  have h' := toLex.injective h
  rcases x with ⟨(_ | _ | _), (_ | _), i⟩ <;> rcases y with ⟨(_ | _ | _), (_ | _), j⟩ <;>
    simp_all [Stop.side]

/-- The position of an end at a point. -/
def Stop.pos : Stop → Pos
  | ⟨.root, true, _⟩ => (.root, false)
  | ⟨l, _, _⟩ => (l, true)

/-- The gap decreases counterclockwise. -/
theorem gap_pos_le {x y : Stop} (h : x.rank ≤ y.rank) : gap y.pos ≤ gap x.pos := by
  rcases x with ⟨(_ | _ | _), (_ | _), i⟩ <;> rcases y with ⟨(_ | _ | _), (_ | _), j⟩ <;>
    simp_all [Stop.rank, Stop.side, Stop.pos, gap, Prod.Lex.toLex_le_toLex]

/-- The number of legs passed counterclockwise from a point to a point. -/
def Stop.legsPassed (x y : Stop) : ℕ :=
  if x.leg = y.leg then
    if toLex (y.corner, y.index) < toLex (x.corner, x.index) then 3 else 0
  else if x.leg.next = y.leg then 1 else 2

/-- A chord in a sheet from a point to a point, not joining the middle of a leg to itself. -/
structure Chord : Type where
  /-- Whether the chord lies in the top sheet. -/
  over : Bool
  /-- The start. -/
  src : Stop
  /-- The end. -/
  tgt : Stop
  apart : src.leg = tgt.leg → (src.corner || tgt.corner) = true

/-- The steps of an end along a chord. -/
def Chord.steps (c : Chord) : List Step :=
  (if c.src.corner = false ∧ c.src.leg = .root then [Step.swing .root c.over false] else []) ++
    (List.range (c.src.legsPassed c.tgt)).flatMap fun j =>
      Step.slide (Leg.next^[j] c.src.leg) ::
        if j + 1 = c.src.legsPassed c.tgt ∧ c.tgt.corner = false then
          if c.tgt.leg = .root then [] else [Step.swing c.tgt.leg c.over false]
        else [Step.swing (Leg.next^[j + 1] c.src.leg) c.over true]

/-- The number of times a chord turns back round the root: it passes the middle of the root and
does not start on it. -/
def Chord.turns (c : Chord) : ℕ :=
  if c.tgt.rank < c.src.rank ∧ ¬(c.src.leg = .root ∧ c.src.corner = false) then 1 else 0

/-- The steps of a chord lead from the position of its source to that of its target. -/
theorem Chord.isPath_steps (c : Chord) : IsPath c.src.pos c.tgt.pos c.steps := by
  obtain ⟨o, ⟨l, k, i⟩, ⟨l', k', i'⟩, h⟩ := c
  unfold Chord.steps Stop.legsPassed
  cases l <;> cases l' <;> cases k <;> cases k' <;>
    first
    | (simp at h; done)
    | (simp only [reduceCtorEq, if_false, if_true, Leg.next, true_and, false_and]
       try split_ifs
       all_goals simp_all [IsPath, Stop.pos, Step.src, Step.tgt, Leg.next, List.range_succ,
         Prod.Lex.toLex_lt_toLex])

/-- The walk of an end along a chord. -/
def Chord.walk (c : Chord) : Walk c.src.pos c.tgt.pos := Walk.ofSteps c.steps c.isPath_steps

/-- As a morphism a chord is one move between the gaps of its points. -/
theorem Chord.walk_hom (c : Chord) (S : T.Obj) (a b : M) :
    c.walk.hom B S a b = move B c.over S a b (gap c.src.pos) (gap c.tgt.pos) := by
  refine Walk.hom_eq_move B c.over S a b _ fun l o' back hm => ?_
  rw [Chord.walk, Walk.steps_ofSteps] at hm
  simp only [Chord.steps, List.mem_append, List.mem_flatMap, List.mem_cons] at hm
  rcases hm with hm | ⟨j, -, hm | hm⟩
  · split_ifs at hm <;> simp_all
  · cases hm
  · split_ifs at hm <;> simp_all

/-- The twist of a chord is that of its turns round the root. -/
theorem Chord.walk_phase (c : Chord) (s : M) :
    c.walk.phase B s = turnPhase B c.over s ^ c.turns := by
  rw [Walk.phase_eq_prod, Chord.walk, Walk.steps_ofSteps]
  obtain ⟨o, ⟨l, k, i⟩, ⟨l', k', i'⟩, h⟩ := c
  unfold Chord.steps Chord.turns Stop.legsPassed Stop.rank
  cases l <;> cases l' <;> cases k <;> cases k' <;>
    first
    | (simp at h; done)
    | (simp only [reduceCtorEq, if_false, if_true, Leg.next, true_and, false_and]
       try split_ifs
       all_goals simp only [Stop.side, Prod.Lex.toLex_lt_toLex, Bool.lt_iff] at *
       all_goals simp at *
       all_goals first | omega | simp_all [Step.phase, Leg.next, List.range_succ])

/-! ### Visits -/

/-- Chords end to end. -/
inductive Visit : Stop → Stop → Type
  /-- No chord. -/
  | nil (x : Stop) : Visit x x
  /-- A chord and chords from its end. -/
  | cons (c : Chord) {z : Stop} (v : Visit c.tgt z) : Visit c.src z

/-- The chords of a visit. -/
def Visit.chords : ∀ {x z : Stop}, Visit x z → List Chord
  | _, _, .nil _ => []
  | _, _, .cons c v => c :: v.chords

/-- The walk of an end along a visit. -/
def Visit.walk : ∀ {x z : Stop}, Visit x z → Walk x.pos z.pos
  | _, _, .nil _ => .nil _
  | _, _, .cons c v => c.walk.append v.walk

/-- The moves of a visit, one for each chord. -/
noncomputable def Visit.hom (S : T.Obj) (a b : M) :
    ∀ {x z : Stop}, Visit x z → (posWord T S a b (gap x.pos) ≅ posWord T S a b (gap z.pos))
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons c v => move B c.over S a b (gap c.src.pos) (gap c.tgt.pos) ≪≫ v.hom S a b

/-- The steps of the walk of a visit are those of its chords in turn. -/
theorem Visit.steps_walk : ∀ {x z : Stop} (v : Visit x z),
    v.walk.steps = v.chords.flatMap Chord.steps
  | _, _, .nil _ => rfl
  | _, _, .cons c v => by
    rw [Visit.walk, Walk.steps_append, Chord.walk, Walk.steps_ofSteps, v.steps_walk]
    rfl

/-- As a morphism a visit is the composite of the moves of its chords. -/
theorem Visit.walk_hom (S : T.Obj) (a b : M) :
    ∀ {x z : Stop} (v : Visit x z), v.walk.hom B S a b = v.hom B S a b
  | _, _, .nil _ => rfl
  | _, _, .cons c v => by
    rw [Visit.walk, Walk.hom_append, c.walk_hom, v.walk_hom, Visit.hom]

/-- The twist of a visit is the product of those of its chords. -/
theorem Visit.walk_phase (s : M) : ∀ {x z : Stop} (v : Visit x z),
    v.walk.phase B s = (v.chords.map fun c => turnPhase B c.over s ^ c.turns).prod
  | _, _, .nil _ => rfl
  | _, _, .cons c v => by
    rw [Visit.walk, Walk.phase_append, c.walk_phase, v.walk_phase, Visit.chords, List.map_cons,
      List.prod_cons]

end SplittingVertex

end FusionTheory
