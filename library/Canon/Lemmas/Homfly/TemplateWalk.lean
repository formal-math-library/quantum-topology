/-
The walk of Kauffman's skein-template algorithm on an abstract system of arcs.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The skein-template walk on a system of arcs

Kauffman's skein-template algorithm walks through an oriented link diagram along its arcs.  What
it uses of the diagram is recorded by a `LinkPoly.Template.Net`: for every arc the crossing at
which it ends, the arc that continues it straight through that crossing, the arc that continues
it along the splice of that crossing, and whether it arrives on the over strand; and the signs of
the crossings.  This file defines the walk on such a system and proves what does not depend on
the diagram.

## Main definitions

* `LinkPoly.Template.walk`: the leaves of the decision tree below a partial walk, with a bound on
  the number of steps; `LinkPoly.Template.Walk`, `LinkPoly.Template.Cont` and
  `LinkPoly.Template.Start` are the same without the bound, at the three kinds of points of a
  walk: before an arc, after a crossing, and before a new component.
* `LinkPoly.Template.Net.switch`: the system with a crossing switched.
* `LinkPoly.Template.Run`: a walk that reaches its end without a fork.

## Main statements

* `LinkPoly.Template.Walk_eq`: one step of the walk.
* `LinkPoly.Template.walk_map`, `LinkPoly.Template.walk_congr_tr`,
  `LinkPoly.Template.walk_congr_net`: the walk commutes with changes of the records, depends on
  the arcs walked only as a set, and reads a crossing only when it meets it for the first time.
* `LinkPoly.Template.Start_fork`: a walk either reaches its end without a fork, or its leaves are
  those of the walk with the crossing of its first fork switched, followed by those of the walk
  that splices this crossing from the start.
-/

namespace LinkPoly

namespace Template

/-- A system of arcs through crossings, as the skein-template walk sees an oriented diagram: an arc
`d` ends at the crossing `hit d`, where it arrives on the over strand if `isOver d` is true; the arc
`str d` continues it straight through that crossing and the arc `turn d` continues it along the
splice of the crossing; `sign` is the sign of a crossing. -/
structure Net (A K : Type*) where
  /-- The crossing at which an arc ends. -/
  hit : A → K
  /-- The arc that continues an arc straight through the crossing at which it ends. -/
  str : A → A
  /-- The arc that continues an arc along the splice of the crossing at which it ends. -/
  turn : A → A
  /-- Whether an arc arrives on the over strand. -/
  isOver : A → Bool
  /-- The sign of a crossing. -/
  sign : K → ℤ

/-- The record of a walk after one more component has been closed. -/
def bump (l : ℕ × ℕ × ℤ × ℕ) : ℕ × ℕ × ℤ × ℕ := (l.1, l.2.1, l.2.2.1, l.2.2.2 + 1)

/-- The record of a walk after a crossing of sign `ε` has been switched. -/
def switchLeaf (ε : ℤ) (l : ℕ × ℕ × ℤ × ℕ) : ℕ × ℕ × ℤ × ℕ :=
  (l.1, l.2.1, l.2.2.1 - 2 * ε, l.2.2.2)

/-- The record of a walk after a crossing of sign `ε` has been spliced. -/
def spliceLeaf (ε : ℤ) (l : ℕ × ℕ × ℤ × ℕ) : ℕ × ℕ × ℤ × ℕ :=
  (l.1 + 1, l.2.1 + (if ε = -1 then 1 else 0), l.2.2.1 - ε, l.2.2.2)

variable {A K : Type*} [DecidableEq A] [DecidableEq K]

/-- The walk starts again along the first arc of `ord` that is not in `tr`, or ends. -/
def startWith (ord : List A) (W : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ))
    (tr : List A) (l : ℕ × ℕ × ℤ × ℕ) : List (ℕ × ℕ × ℤ × ℕ) :=
  match ord.find? fun a => decide (a ∉ tr) with
  | some a => W tr a l
  | none => [l]

/-- The walk goes on along the arc `d'`, or closes a component if that arc has been walked. -/
def contWith (ord : List A) (W : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ))
    (tr : List A) (d' : A) (l : ℕ × ℕ × ℤ × ℕ) : List (ℕ × ℕ × ℤ × ℕ) :=
  if d' ∈ tr then startWith ord W tr (bump l) else W tr d' l

/-- One step of the walk along the arc `d`, the rest of the walk being `W`. -/
def stepWith (N : Net A K) (ord : List A)
    (W : List K → List K → List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ))
    (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ) : List (ℕ × ℕ × ℤ × ℕ) :=
  if N.hit d ∈ sp then contWith ord (W sp (N.hit d :: vis)) (d :: tr) (N.turn d) l
  else if N.hit d ∈ vis ∨ N.isOver d = true then
    contWith ord (W sp (N.hit d :: vis)) (d :: tr) (N.str d) l
  else
    contWith ord (W sp (N.hit d :: vis)) (d :: tr) (N.str d) (switchLeaf (N.sign (N.hit d)) l) ++
      contWith ord (W (N.hit d :: sp) (N.hit d :: vis)) (d :: tr) (N.turn d)
        (spliceLeaf (N.sign (N.hit d)) l)

/-- The leaves of the decision tree below a partial walk, with a bound on the number of steps. -/
def walk (N : Net A K) (ord : List A) :
    ℕ → List K → List K → List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)
  | 0 => fun _ _ _ _ _ => []
  | fuel + 1 => stepWith N ord (walk N ord fuel)

theorem walk_succ (N : Net A K) (ord : List A) (fuel : ℕ) :
    walk N ord (fuel + 1) = stepWith N ord (walk N ord fuel) := rfl

theorem startWith_congr {ord : List A} {W W' : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)}
    {tr : List A} (h : ∀ a l, a ∉ tr → W tr a l = W' tr a l) (l : ℕ × ℕ × ℤ × ℕ) :
    startWith ord W tr l = startWith ord W' tr l := by
  unfold startWith
  cases hf : ord.find? fun a => decide (a ∉ tr) with
  | none => rfl
  | some a =>
    have := List.find?_some hf
    exact h a l (by simpa using this)

theorem contWith_congr {ord : List A} {W W' : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)}
    {tr : List A} (h : ∀ a l, a ∉ tr → W tr a l = W' tr a l) (d' : A) (l : ℕ × ℕ × ℤ × ℕ) :
    contWith ord W tr d' l = contWith ord W' tr d' l := by
  unfold contWith
  split_ifs with hm
  · exact startWith_congr h _
  · exact h d' l hm

theorem stepWith_congr (N : Net A K) (ord : List A)
    {W W' : List K → List K → List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)}
    {tr : List A} {d : A}
    (h : ∀ sp vis a l, a ∉ d :: tr → W sp vis (d :: tr) a l = W' sp vis (d :: tr) a l)
    (sp vis : List K) (l : ℕ × ℕ × ℤ × ℕ) :
    stepWith N ord W sp vis tr d l = stepWith N ord W' sp vis tr d l := by
  unfold stepWith
  rw [contWith_congr (h sp (N.hit d :: vis)) (N.turn d) l,
    contWith_congr (h sp (N.hit d :: vis)) (N.str d) l,
    contWith_congr (h sp (N.hit d :: vis)) (N.str d) (switchLeaf (N.sign (N.hit d)) l),
    contWith_congr (h (N.hit d :: sp) (N.hit d :: vis)) (N.turn d)
      (spliceLeaf (N.sign (N.hit d)) l)]

/-! ### Maps of the records -/

theorem startWith_map {ord : List A}
    {W : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)} {tr : List A}
    (f : ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℤ × ℕ) (h : ∀ a l, W tr a (f l) = (W tr a l).map f)
    (l : ℕ × ℕ × ℤ × ℕ) : startWith ord W tr (f l) = (startWith ord W tr l).map f := by
  unfold startWith
  cases ord.find? fun a => decide (a ∉ tr) with
  | none => rfl
  | some a => exact h a l

theorem contWith_map {ord : List A}
    {W : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)} {tr : List A}
    (f : ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℤ × ℕ) (hb : ∀ l, f (bump l) = bump (f l))
    (h : ∀ a l, W tr a (f l) = (W tr a l).map f) (d' : A) (l : ℕ × ℕ × ℤ × ℕ) :
    contWith ord W tr d' (f l) = (contWith ord W tr d' l).map f := by
  unfold contWith
  split_ifs
  · rw [← hb]
    exact startWith_map f h _
  · exact h d' l

/-- A change of the records that commutes with the three operations of the walk can be made at
the start or at the leaves. -/
theorem walk_map (N : Net A K) (ord : List A) (f : ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℤ × ℕ)
    (hb : ∀ l, f (bump l) = bump (f l)) (hsw : ∀ ε l, f (switchLeaf ε l) = switchLeaf ε (f l))
    (hsp : ∀ ε l, f (spliceLeaf ε l) = spliceLeaf ε (f l)) :
    ∀ (fuel : ℕ) (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ),
      walk N ord fuel sp vis tr d (f l) = (walk N ord fuel sp vis tr d l).map f := by
  intro fuel
  induction fuel with
  | zero => intro sp vis tr d l; rfl
  | succ fuel ih =>
    intro sp vis tr d l
    rw [walk_succ]
    unfold stepWith
    split_ifs
    · exact contWith_map f hb (fun a l => ih _ _ _ a l) _ _
    · exact contWith_map f hb (fun a l => ih _ _ _ a l) _ _
    · rw [List.map_append, ← hsw, ← hsp]
      exact congrArg₂ (· ++ ·) (contWith_map f hb (fun a l => ih _ _ _ a l) _ _)
        (contWith_map f hb (fun a l => ih _ _ _ a l) _ _)

/-! ### The lists of walked arcs and of crossings -/

theorem startWith_congr_tr {ord : List A}
    {W W' : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)} {tr tr' : List A}
    (hm : ∀ a, a ∈ tr ↔ a ∈ tr') (h : ∀ a l, a ∉ tr → W tr a l = W' tr' a l)
    (l : ℕ × ℕ × ℤ × ℕ) : startWith ord W tr l = startWith ord W' tr' l := by
  unfold startWith
  have e : (fun a => decide (a ∉ tr)) = fun a => decide (a ∉ tr') := by
    funext a
    exact decide_eq_decide.mpr (not_congr (hm a))
  rw [← e]
  cases hf : ord.find? fun a => decide (a ∉ tr) with
  | none => rfl
  | some a =>
    have := List.find?_some hf
    exact h a l (by simpa using this)

theorem contWith_congr_tr {ord : List A}
    {W W' : List A → A → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)} {tr tr' : List A}
    (hm : ∀ a, a ∈ tr ↔ a ∈ tr') (h : ∀ a l, a ∉ tr → W tr a l = W' tr' a l) (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ) : contWith ord W tr d' l = contWith ord W' tr' d' l := by
  unfold contWith
  by_cases hd : d' ∈ tr
  · rw [if_pos hd, if_pos ((hm d').mp hd)]
    exact startWith_congr_tr hm h _
  · rw [if_neg hd, if_neg (fun h' => hd ((hm d').mpr h'))]
    exact h d' l hd

/-- The walk depends on the list of the arcs walked only through the set of its members. -/
theorem walk_congr_tr (N : Net A K) (ord : List A) :
    ∀ (fuel : ℕ) (sp vis : List K) (tr tr' : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ),
      (∀ a, a ∈ tr ↔ a ∈ tr') →
      walk N ord fuel sp vis tr d l = walk N ord fuel sp vis tr' d l := by
  intro fuel
  induction fuel with
  | zero => intro sp vis tr tr' d l _; rfl
  | succ fuel ih =>
    intro sp vis tr tr' d l hm
    have hm' : ∀ a, a ∈ d :: tr ↔ a ∈ d :: tr' := fun a => by
      rw [List.mem_cons, List.mem_cons, hm a]
    rw [walk_succ]
    unfold stepWith
    rw [contWith_congr_tr hm' (fun a l _ => ih sp _ _ _ a l hm') (N.turn d) l,
      contWith_congr_tr hm' (fun a l _ => ih sp _ _ _ a l hm') (N.str d) l,
      contWith_congr_tr hm' (fun a l _ => ih sp _ _ _ a l hm') (N.str d)
        (switchLeaf (N.sign (N.hit d)) l),
      contWith_congr_tr hm' (fun a l _ => ih (N.hit d :: sp) _ _ _ a l hm') (N.turn d)
        (spliceLeaf (N.sign (N.hit d)) l)]

/-- Two systems of arcs with the same arcs, which agree on the crossings not yet met, have the
same walk. -/
theorem walk_congr_net (N N' : Net A K) (ord : List A) (hh : N'.hit = N.hit)
    (hs : N'.str = N.str) (ht : N'.turn = N.turn) :
    ∀ (fuel : ℕ) (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ),
      (∀ a, N.hit a ∉ sp → N.hit a ∉ vis →
        N'.isOver a = N.isOver a ∧ N'.sign (N.hit a) = N.sign (N.hit a)) →
      walk N' ord fuel sp vis tr d l = walk N ord fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero => intro sp vis tr d l _; rfl
  | succ fuel ih =>
    intro sp vis tr d l h
    have h1 : ∀ a, N.hit a ∉ sp → N.hit a ∉ N.hit d :: vis →
        N'.isOver a = N.isOver a ∧ N'.sign (N.hit a) = N.sign (N.hit a) :=
      fun a ha hv => h a ha fun hv' => hv (List.mem_cons_of_mem _ hv')
    have h2 : ∀ a, N.hit a ∉ N.hit d :: sp → N.hit a ∉ N.hit d :: vis →
        N'.isOver a = N.isOver a ∧ N'.sign (N.hit a) = N.sign (N.hit a) :=
      fun a ha hv => h a (fun ha' => ha (List.mem_cons_of_mem _ ha'))
        fun hv' => hv (List.mem_cons_of_mem _ hv')
    rw [walk_succ, walk_succ]
    unfold stepWith
    rw [hh, hs, ht]
    by_cases c1 : N.hit d ∈ sp
    · rw [if_pos c1, if_pos c1]
      exact contWith_congr (fun a l _ => ih sp _ _ a l h1) _ _
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : N.hit d ∈ vis
      · rw [if_pos (Or.inl c2), if_pos (Or.inl c2)]
        exact contWith_congr (fun a l _ => ih sp _ _ a l h1) _ _
      · obtain ⟨e1, e2⟩ := h d c1 c2
        rw [e1, e2]
        by_cases c3 : N.isOver d = true
        · rw [if_pos (Or.inr c3), if_pos (Or.inr c3)]
          exact contWith_congr (fun a l _ => ih sp _ _ a l h1) _ _
        · rw [if_neg (by tauto), if_neg (by tauto)]
          exact congrArg₂ (· ++ ·) (contWith_congr (fun a l _ => ih sp _ _ a l h1) _ _)
            (contWith_congr (fun a l _ => ih _ _ _ a l h2) _ _)

/-! ### The bound on the number of steps -/

theorem card_toFinset_cons {tr : List A} {d : A} (hd : d ∉ tr) :
    (d :: tr).toFinset.card = tr.toFinset.card + 1 := by
  rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hd)]

section Fintype

variable [Fintype A]

theorem card_toFinset_lt {tr : List A} {d : A} (hd : d ∉ tr) :
    tr.toFinset.card < Fintype.card A :=
  Finset.card_lt_univ_of_notMem (x := d) (by simpa using hd)


/-- The bound on the number of steps is irrelevant once it is at least the number of arcs not
yet walked. -/
theorem walk_add_fuel (N : Net A K) (ord : List A) (k : ℕ) :
    ∀ (fuel : ℕ) (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ), d ∉ tr →
      Fintype.card A ≤ tr.toFinset.card + fuel →
      walk N ord (fuel + k) sp vis tr d l = walk N ord fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l hd hf
    have := card_toFinset_lt hd
    omega
  | succ fuel ih =>
    intro sp vis tr d l hd hf
    have e1 : fuel + 1 + k = (fuel + k) + 1 := by omega
    rw [e1, walk_succ, walk_succ]
    refine stepWith_congr N ord (fun sp vis a l ha => ih sp vis _ a l ha ?_) sp vis l
    rw [card_toFinset_cons hd]
    omega

/-- Below a walk there is at least one leaf. -/
theorem walk_ne_nil (N : Net A K) (ord : List A) :
    ∀ (fuel : ℕ) (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ), d ∉ tr →
      Fintype.card A ≤ tr.toFinset.card + fuel → walk N ord fuel sp vis tr d l ≠ [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l hd hf
    have := card_toFinset_lt hd
    omega
  | succ fuel ih =>
    intro sp vis tr d l hd hf
    have hf' : Fintype.card A ≤ (d :: tr).toFinset.card + fuel := by
      rw [card_toFinset_cons hd]
      omega
    have hc : ∀ (sp' : List K) (d' : A) (l' : ℕ × ℕ × ℤ × ℕ),
        contWith ord (walk N ord fuel sp' (N.hit d :: vis)) (d :: tr) d' l' ≠ [] := by
      intro sp' d' l'
      unfold contWith startWith
      split_ifs with hm
      · cases hfind : ord.find? fun a => decide (a ∉ d :: tr) with
        | none => simp
        | some a =>
          have := List.find?_some hfind
          exact ih _ _ _ a _ (by simpa using this) hf'
      · exact ih _ _ _ d' _ hm hf'
    rw [walk_succ]
    unfold stepWith
    split_ifs
    · exact hc _ _ _
    · exact hc _ _ _
    · exact fun h => hc _ _ _ (List.append_eq_nil_iff.mp h).1

/-- The leaves of the decision tree below a partial walk that has spliced the crossings in `sp`,
has met the crossings in `vis`, has walked the arcs in `tr` and is about to walk the arc `d`. -/
def Walk (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A) (d : A)
    (l : ℕ × ℕ × ℤ × ℕ) : List (ℕ × ℕ × ℤ × ℕ) :=
  walk N ord (Fintype.card A - tr.toFinset.card) sp vis tr d l

/-- The leaves of the decision tree below the point where the walk starts a new component. -/
def Start (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A) (l : ℕ × ℕ × ℤ × ℕ) :
    List (ℕ × ℕ × ℤ × ℕ) :=
  startWith ord (Walk N ord sp vis) tr l

/-- The leaves of the decision tree below the point where the walk is about to go on along the
arc `d'`, or to close a component if that arc has been walked. -/
def Cont (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A) (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ) : List (ℕ × ℕ × ℤ × ℕ) :=
  contWith ord (Walk N ord sp vis) tr d' l

/-- With a bound that is large enough the bounded walk is the walk. -/
theorem walk_eq_Walk (N : Net A K) (ord : List A) (fuel : ℕ) (sp vis : List K) (tr : List A)
    (d : A) (l : ℕ × ℕ × ℤ × ℕ) (hd : d ∉ tr) (hf : Fintype.card A ≤ tr.toFinset.card + fuel) :
    walk N ord fuel sp vis tr d l = Walk N ord sp vis tr d l := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = (Fintype.card A - tr.toFinset.card) + k :=
    ⟨fuel - (Fintype.card A - tr.toFinset.card), by omega⟩
  exact walk_add_fuel N ord k _ sp vis tr d l hd (by omega)

/-- One step of the walk. -/
theorem Walk_eq (N : Net A K) (ord : List A) (sp vis : List K) {tr : List A} {d : A}
    (l : ℕ × ℕ × ℤ × ℕ) (hd : d ∉ tr) :
    Walk N ord sp vis tr d l =
      if N.hit d ∈ sp then Cont N ord sp (N.hit d :: vis) (d :: tr) (N.turn d) l
      else if N.hit d ∈ vis ∨ N.isOver d = true then
        Cont N ord sp (N.hit d :: vis) (d :: tr) (N.str d) l
      else
        Cont N ord sp (N.hit d :: vis) (d :: tr) (N.str d) (switchLeaf (N.sign (N.hit d)) l) ++
          Cont N ord (N.hit d :: sp) (N.hit d :: vis) (d :: tr) (N.turn d)
            (spliceLeaf (N.sign (N.hit d)) l) := by
  have h1 := card_toFinset_lt hd
  have h2 : Fintype.card A - tr.toFinset.card =
      (Fintype.card A - (d :: tr).toFinset.card) + 1 := by
    rw [card_toFinset_cons hd]
    omega
  unfold Walk
  rw [h2, walk_succ]
  rfl

theorem Cont_eq (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A) (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ) :
    Cont N ord sp vis tr d' l =
      if d' ∈ tr then Start N ord sp vis tr (bump l) else Walk N ord sp vis tr d' l := rfl

theorem Start_eq (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A)
    (l : ℕ × ℕ × ℤ × ℕ) :
    Start N ord sp vis tr l =
      match ord.find? fun a => decide (a ∉ tr) with
      | some a => Walk N ord sp vis tr a l
      | none => [l] := rfl

theorem Walk_ne_nil (N : Net A K) (ord : List A) (sp vis : List K) {tr : List A} {d : A}
    (l : ℕ × ℕ × ℤ × ℕ) (hd : d ∉ tr) : Walk N ord sp vis tr d l ≠ [] :=
  walk_ne_nil N ord _ sp vis tr d l hd (by have := card_toFinset_lt hd; omega)

theorem Start_ne_nil (N : Net A K) (ord : List A) (sp vis : List K) (tr : List A)
    (l : ℕ × ℕ × ℤ × ℕ) : Start N ord sp vis tr l ≠ [] := by
  rw [Start_eq]
  cases hf : ord.find? fun a => decide (a ∉ tr) with
  | none => simp
  | some a =>
    have := List.find?_some hf
    exact Walk_ne_nil N ord sp vis l (by simpa using this)

theorem Walk_map (N : Net A K) (ord : List A) (f : ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℤ × ℕ)
    (hb : ∀ l, f (bump l) = bump (f l)) (hsw : ∀ ε l, f (switchLeaf ε l) = switchLeaf ε (f l))
    (hsp : ∀ ε l, f (spliceLeaf ε l) = spliceLeaf ε (f l)) (sp vis : List K) (tr : List A) (d : A)
    (l : ℕ × ℕ × ℤ × ℕ) :
    Walk N ord sp vis tr d (f l) = (Walk N ord sp vis tr d l).map f :=
  walk_map N ord f hb hsw hsp _ sp vis tr d l

theorem Cont_map (N : Net A K) (ord : List A) (f : ℕ × ℕ × ℤ × ℕ → ℕ × ℕ × ℤ × ℕ)
    (hb : ∀ l, f (bump l) = bump (f l)) (hsw : ∀ ε l, f (switchLeaf ε l) = switchLeaf ε (f l))
    (hsp : ∀ ε l, f (spliceLeaf ε l) = spliceLeaf ε (f l)) (sp vis : List K) (tr : List A) (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ) : Cont N ord sp vis tr d' (f l) = (Cont N ord sp vis tr d' l).map f :=
  contWith_map f hb (fun a l => Walk_map N ord f hb hsw hsp sp vis tr a l) d' l

theorem Walk_congr_tr (N : Net A K) (ord : List A) (sp vis : List K) {tr tr' : List A} (d : A)
    (l : ℕ × ℕ × ℤ × ℕ) (hm : ∀ a, a ∈ tr ↔ a ∈ tr') :
    Walk N ord sp vis tr d l = Walk N ord sp vis tr' d l := by
  have e : tr.toFinset = tr'.toFinset := by
    ext a
    simp [hm a]
  unfold Walk
  rw [e]
  exact walk_congr_tr N ord _ sp vis tr tr' d l hm

theorem Start_congr_tr (N : Net A K) (ord : List A) (sp vis : List K) {tr tr' : List A}
    (l : ℕ × ℕ × ℤ × ℕ) (hm : ∀ a, a ∈ tr ↔ a ∈ tr') :
    Start N ord sp vis tr l = Start N ord sp vis tr' l :=
  startWith_congr_tr hm (fun a l _ => Walk_congr_tr N ord sp vis a l hm) l

theorem Cont_congr_tr (N : Net A K) (ord : List A) (sp vis : List K) {tr tr' : List A} (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ) (hm : ∀ a, a ∈ tr ↔ a ∈ tr') :
    Cont N ord sp vis tr d' l = Cont N ord sp vis tr' d' l :=
  contWith_congr_tr hm (fun a l _ => Walk_congr_tr N ord sp vis a l hm) d' l

theorem Walk_congr_net (N N' : Net A K) (ord : List A) (hh : N'.hit = N.hit)
    (hs : N'.str = N.str) (ht : N'.turn = N.turn) (sp vis : List K) (tr : List A) (d : A)
    (l : ℕ × ℕ × ℤ × ℕ)
    (h : ∀ a, N.hit a ∉ sp → N.hit a ∉ vis →
      N'.isOver a = N.isOver a ∧ N'.sign (N.hit a) = N.sign (N.hit a)) :
    Walk N' ord sp vis tr d l = Walk N ord sp vis tr d l :=
  walk_congr_net N N' ord hh hs ht _ sp vis tr d l h

theorem Cont_congr_net (N N' : Net A K) (ord : List A) (hh : N'.hit = N.hit)
    (hs : N'.str = N.str) (ht : N'.turn = N.turn) (sp vis : List K) (tr : List A) (d' : A)
    (l : ℕ × ℕ × ℤ × ℕ)
    (h : ∀ a, N.hit a ∉ sp → N.hit a ∉ vis →
      N'.isOver a = N.isOver a ∧ N'.sign (N.hit a) = N.sign (N.hit a)) :
    Cont N' ord sp vis tr d' l = Cont N ord sp vis tr d' l :=
  contWith_congr (fun a l _ => Walk_congr_net N N' ord hh hs ht sp vis tr a l h) d' l

/-! ### The first fork -/

/-- The system of arcs with the crossing `x` switched. -/
def Net.switch (N : Net A K) (x : K) : Net A K where
  hit := N.hit
  str := N.str
  turn := N.turn
  isOver d := if N.hit d = x then !N.isOver d else N.isOver d
  sign k := if k = x then -N.sign k else N.sign k

/-- The arc along which a walk that does not fork leaves the crossing at the end of `d`. -/
def Net.exit (N : Net A K) (sp : List K) (d : A) : A :=
  if N.hit d ∈ sp then N.turn d else N.str d

/-- The system of arcs has the incidences of a diagram: `src` gives the crossing at which an arc
starts; the arcs that continue an arc start at the crossing at which it ends; no two arcs are
continued by the same arc, straight or along the splice; and two arcs that end at the same
crossing are continued by the same two arcs, in exchanged roles. -/
structure Net.IsRegular (N : Net A K) (src : A → K) : Prop where
  /-- Different arcs are continued straight by different arcs. -/
  str_injective : Function.Injective N.str
  /-- Different arcs are continued along a splice by different arcs. -/
  turn_injective : Function.Injective N.turn
  /-- The arc that continues an arc straight starts where the arc ends. -/
  src_str : ∀ d, src (N.str d) = N.hit d
  /-- The arc that continues an arc along the splice starts where the arc ends. -/
  src_turn : ∀ d, src (N.turn d) = N.hit d
  /-- Two arcs that end at the same crossing exchange their continuations. -/
  eq_or_of_hit_eq : ∀ d d', N.hit d = N.hit d' →
    d = d' ∨ (N.turn d = N.str d' ∧ N.str d = N.turn d')

/-- `Run N ord sp vis tr d c tr' c'`: the walk that has met the crossings in `vis`, has walked
the arcs in `tr`, has counted `c` components and is about to walk the arc `d` goes on to its end
without a fork; at the end it has walked the arcs in `tr'` and has counted `c'` components. -/
inductive Run (N : Net A K) (ord : List A) (sp : List K) :
    List K → List A → A → ℕ → List A → ℕ → Prop
  | next {vis : List K} {tr : List A} {d : A} {c : ℕ} {tr' : List A} {c' : ℕ}
      (h : N.hit d ∈ sp ∨ N.hit d ∈ vis ∨ N.isOver d = true) (hn : N.exit sp d ∉ d :: tr)
      (hr : Run N ord sp (N.hit d :: vis) (d :: tr) (N.exit sp d) c tr' c') :
      Run N ord sp vis tr d c tr' c'
  | close {vis : List K} {tr : List A} {d : A} {c : ℕ} {a : A} {tr' : List A} {c' : ℕ}
      (h : N.hit d ∈ sp ∨ N.hit d ∈ vis ∨ N.isOver d = true) (hn : N.exit sp d ∈ d :: tr)
      (ha : (ord.find? fun a => decide (a ∉ d :: tr)) = some a)
      (hr : Run N ord sp (N.hit d :: vis) (d :: tr) a (c + 1) tr' c') :
      Run N ord sp vis tr d c tr' c'
  | last {vis : List K} {tr : List A} {d : A} {c : ℕ}
      (h : N.hit d ∈ sp ∨ N.hit d ∈ vis ∨ N.isOver d = true) (hn : N.exit sp d ∈ d :: tr)
      (ha : (ord.find? fun a => decide (a ∉ d :: tr)) = none) :
      Run N ord sp vis tr d c (d :: tr) (c + 1)

theorem bump_switchLeaf (ε : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    switchLeaf ε (bump l) = bump (switchLeaf ε l) := rfl

theorem bump_spliceLeaf (ε : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    spliceLeaf ε (bump l) = bump (spliceLeaf ε l) := rfl

theorem switchLeaf_comm (ε ε' : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    switchLeaf ε (switchLeaf ε' l) = switchLeaf ε' (switchLeaf ε l) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [switchLeaf]
  ring

theorem switchLeaf_spliceLeaf (ε ε' : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    switchLeaf ε (spliceLeaf ε' l) = spliceLeaf ε' (switchLeaf ε l) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [switchLeaf, spliceLeaf]
  ring

theorem spliceLeaf_comm (ε ε' : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    spliceLeaf ε (spliceLeaf ε' l) = spliceLeaf ε' (spliceLeaf ε l) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp only [spliceLeaf]
    omega
  · simp only [spliceLeaf]
    ring

/-- A step of the walk that does not fork. -/
theorem Walk_eq_of_not_fork (N : Net A K) (ord : List A) (sp vis : List K) {tr : List A} {d : A}
    (l : ℕ × ℕ × ℤ × ℕ) (hd : d ∉ tr)
    (h : N.hit d ∈ sp ∨ N.hit d ∈ vis ∨ N.isOver d = true) :
    Walk N ord sp vis tr d l = Cont N ord sp (N.hit d :: vis) (d :: tr) (N.exit sp d) l := by
  rw [Walk_eq N ord sp vis l hd]
  unfold Net.exit
  by_cases c1 : N.hit d ∈ sp
  · rw [if_pos c1, if_pos c1]
  · rw [if_neg c1, if_neg c1, if_pos (h.resolve_left c1)]

theorem Walk_fork (N : Net A K) (ord : List A) :
    ∀ (n : ℕ) (sp vis : List K) (tr : List A) (d : A) (l : ℕ × ℕ × ℤ × ℕ),
      Fintype.card A - tr.toFinset.card = n → d ∉ tr →
      (∃ tr' c', Run N ord sp vis tr d l.2.2.2 tr' c' ∧
        Walk N ord sp vis tr d l = [(l.1, l.2.1, l.2.2.1, c')]) ∨
      ∃ x, x ∉ sp ∧ x ∉ vis ∧ Walk N ord sp vis tr d l =
        (Walk (N.switch x) ord sp vis tr d l).map (switchLeaf (N.sign x)) ++
          (Walk N ord (x :: sp) vis tr d l).map (spliceLeaf (N.sign x)) := by
  intro n
  induction n with
  | zero =>
    intro sp vis tr d l hn hd
    have := card_toFinset_lt hd
    omega
  | succ n ih =>
    intro sp vis tr d l hn hd
    have hn' : Fintype.card A - (d :: tr).toFinset.card = n := by
      rw [card_toFinset_cons hd]
      omega
    by_cases h : N.hit d ∈ sp ∨ N.hit d ∈ vis ∨ N.isOver d = true
    · -- no fork at this step
      rw [Walk_eq_of_not_fork N ord sp vis l hd h]
      have lift : ∀ x, x ∉ sp → x ∉ N.hit d :: vis →
          Walk (N.switch x) ord sp vis tr d l =
              Cont (N.switch x) ord sp (N.hit d :: vis) (d :: tr) (N.exit sp d) l ∧
            Walk N ord (x :: sp) vis tr d l =
              Cont N ord (x :: sp) (N.hit d :: vis) (d :: tr) (N.exit sp d) l := by
        intro x hx hxv
        have hne : N.hit d ≠ x := fun e => hxv (e ▸ List.mem_cons_self)
        constructor
        · have h' : (N.switch x).hit d ∈ sp ∨ (N.switch x).hit d ∈ vis ∨
              (N.switch x).isOver d = true := by
            simpa [Net.switch, hne] using h
          exact Walk_eq_of_not_fork (N.switch x) ord sp vis l hd h'
        · have h' : N.hit d ∈ x :: sp ∨ N.hit d ∈ vis ∨ N.isOver d = true := by
            rcases h with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr h
          have e : N.exit (x :: sp) d = N.exit sp d := by
            unfold Net.exit
            simp [hne]
          rw [Walk_eq_of_not_fork N ord (x :: sp) vis l hd h', e]
      rw [Cont_eq]
      by_cases hm : N.exit sp d ∈ d :: tr
      · rw [if_pos hm, Start_eq]
        cases hf : ord.find? fun a => decide (a ∉ d :: tr) with
        | none => exact Or.inl ⟨_, _, Run.last h hm hf, rfl⟩
        | some a =>
          have ha : a ∉ d :: tr := by simpa using List.find?_some hf
          rcases ih sp (N.hit d :: vis) (d :: tr) a (bump l) hn' ha with
            ⟨tr', c', hr, e⟩ | ⟨x, hx, hxv, e⟩
          · exact Or.inl ⟨tr', c', Run.close h hm hf hr, e⟩
          · refine Or.inr ⟨x, hx, fun hv => hxv (List.mem_cons_of_mem _ hv), ?_⟩
            obtain ⟨e1, e2⟩ := lift x hx hxv
            rw [e1, e2, Cont_eq, Cont_eq, if_pos hm, if_pos hm, Start_eq, Start_eq, hf]
            exact e
      · rw [if_neg hm]
        rcases ih sp (N.hit d :: vis) (d :: tr) (N.exit sp d) l hn' hm with
          ⟨tr', c', hr, e⟩ | ⟨x, hx, hxv, e⟩
        · exact Or.inl ⟨tr', c', Run.next h hm hr, e⟩
        · refine Or.inr ⟨x, hx, fun hv => hxv (List.mem_cons_of_mem _ hv), ?_⟩
          obtain ⟨e1, e2⟩ := lift x hx hxv
          rw [e1, e2, Cont_eq, Cont_eq, if_neg hm, if_neg hm]
          exact e
    · -- the fork
      have c1 : N.hit d ∉ sp := fun c => h (Or.inl c)
      have c2 : ¬ (N.hit d ∈ vis ∨ N.isOver d = true) := fun c => h (Or.inr c)
      have c3 : N.hit d ∉ vis := fun c => c2 (Or.inl c)
      refine Or.inr ⟨N.hit d, c1, c3, ?_⟩
      rw [Walk_eq N ord sp vis l hd, if_neg c1, if_neg c2]
      have e1 : Walk (N.switch (N.hit d)) ord sp vis tr d l =
          Cont N ord sp (N.hit d :: vis) (d :: tr) (N.str d) l := by
        rw [Walk_eq (N.switch (N.hit d)) ord sp vis l hd]
        have h1 : (N.switch (N.hit d)).hit d ∉ sp := c1
        have h2 : (N.switch (N.hit d)).hit d ∈ vis ∨ (N.switch (N.hit d)).isOver d = true := by
          right
          have : N.isOver d = false := by
            cases hq : N.isOver d
            · rfl
            · exact absurd (Or.inr hq) c2
          simp [Net.switch, this]
        rw [if_neg h1, if_pos h2]
        refine Cont_congr_net N (N.switch (N.hit d)) ord rfl rfl rfl sp _ _ _ l ?_
        intro a _ ha
        have hne : N.hit a ≠ N.hit d := fun e => ha (e ▸ List.mem_cons_self)
        simp [Net.switch, hne]
      have e2 : Walk N ord (N.hit d :: sp) vis tr d l =
          Cont N ord (N.hit d :: sp) (N.hit d :: vis) (d :: tr) (N.turn d) l := by
        rw [Walk_eq N ord (N.hit d :: sp) vis l hd, if_pos List.mem_cons_self]
      rw [e1, e2, ← Cont_map N ord _ (bump_switchLeaf _) (fun ε l => switchLeaf_comm _ ε l)
        (fun ε l => switchLeaf_spliceLeaf _ ε l),
        ← Cont_map N ord _ (bump_spliceLeaf _) (fun ε l => (switchLeaf_spliceLeaf ε _ l).symm)
          (fun ε l => spliceLeaf_comm _ ε l)]

/-- **The first fork.**  The walk from its start either reaches its end without a fork, or it
forks for the first time at a crossing `x`: then its leaves are those of the walk through the
system with `x` switched, followed by those of the walk that splices `x` from the start. -/
theorem Start_fork (N : Net A K) (ord : List A) (l : ℕ × ℕ × ℤ × ℕ) :
    (∃ c', ((ord.find? fun a => decide (a ∉ ([] : List A))) = none ∧ c' = l.2.2.2 ∨
        ∃ a tr', (ord.find? fun a => decide (a ∉ ([] : List A))) = some a ∧
          Run N ord [] [] [] a l.2.2.2 tr' c') ∧
      Start N ord [] [] [] l = [(l.1, l.2.1, l.2.2.1, c')]) ∨
    ∃ x, Start N ord [] [] [] l =
      (Start (N.switch x) ord [] [] [] l).map (switchLeaf (N.sign x)) ++
        (Start N ord [x] [] [] l).map (spliceLeaf (N.sign x)) := by
  rw [Start_eq]
  cases hf : ord.find? fun a => decide (a ∉ ([] : List A)) with
  | none => exact Or.inl ⟨l.2.2.2, Or.inl ⟨rfl, rfl⟩, rfl⟩
  | some a =>
    rcases Walk_fork N ord _ [] [] [] a l rfl (by simp) with ⟨tr', c', hr, e⟩ | ⟨x, -, -, e⟩
    · exact Or.inl ⟨c', Or.inr ⟨a, tr', rfl, hr⟩, e⟩
    · refine Or.inr ⟨x, ?_⟩
      rw [Start_eq, Start_eq, hf]
      exact e

end Fintype

end Template

end LinkPoly
