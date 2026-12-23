import Canon.Jacobi.Diagram
import Canon.Lemmas.ChordDiagram.Splice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image

/-!
# Resolving the trivalent vertices of a graph along a circle

Let `G` be a uni-trivalent graph. A state is a set `R` of trivalent vertices that are still to be
resolved and a list `ls` of half-edges, the ends that stand on an oriented circle. A site is a
slot `(v, i)` of a vertex of `R` whose edge has its other end `h` on the circle. The STU relation
resolves it: `h` is replaced by the two half-edges in the slots `i + 2`, `i + 1` of `v`, in this
order, minus the same in the other order. When no vertex is left the ends are the feet of chords,
and the result is the class of the chord diagram modulo the four-term relations.

This file sets up states and their values, for one choice of sites. That the value does not
depend on the choice is proved in `Canon.Lemmas.Jacobi.Resolution.Independence`.

## Main definitions

* `Jacobi.Diagram.IsLiveClosed`: a set of vertices and a list of ends are closed under the edges.
* `Jacobi.Diagram.IsState`: the states.
* `Jacobi.Diagram.IsSite`: the sites of a state.
* `Jacobi.Diagram.chordWord`: the class of the chord diagram read along a list of ends.
* `Jacobi.Diagram.resolve`: the value of a state.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

section replaceEnd

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The list `ls` in which every occurrence of `h` is replaced by the list `l`. -/
def replaceEnd (h : α) (l ls : List α) : List α :=
  ls.flatMap fun x => if x = h then l else [x]

/-- Replacing in the empty list. -/
@[simp]
theorem replaceEnd_nil (h : α) (l : List α) : replaceEnd h l [] = [] := rfl

/-- Replacing in a list, from its first element. -/
theorem replaceEnd_cons (h : α) (l : List α) (x : α) (ls : List α) :
    replaceEnd h l (x :: ls) = (if x = h then l else [x]) ++ replaceEnd h l ls :=
  List.flatMap_cons ..

/-- Replacing respects concatenation. -/
theorem replaceEnd_append (h : α) (l A B : List α) :
    replaceEnd h l (A ++ B) = replaceEnd h l A ++ replaceEnd h l B :=
  List.flatMap_append ..

/-- Replacing an element that does not occur changes nothing. -/
theorem replaceEnd_of_notMem {h : α} (l : List α) {ls : List α} (hh : h ∉ ls) :
    replaceEnd h l ls = ls := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    rw [replaceEnd_cons, if_neg fun e : x = h => hh (e ▸ List.mem_cons_self),
      ih fun e => hh (List.mem_cons_of_mem _ e)]
    rfl

/-- Replacing an element that occurs once. -/
theorem replaceEnd_eq_append {h : α} (l : List α) {A B : List α} (hA : h ∉ A) (hB : h ∉ B) :
    replaceEnd h l (A ++ h :: B) = A ++ l ++ B := by
  rw [replaceEnd_append, replaceEnd_cons, if_pos rfl, replaceEnd_of_notMem l hA,
    replaceEnd_of_notMem l hB, List.append_assoc]

omit [DecidableEq α] in
/-- A list without repetitions that contains `h` splits at `h`. -/
theorem exists_split_of_mem {h : α} {ls : List α} (hnd : ls.Nodup) (hh : h ∈ ls) :
    ∃ A B, ls = A ++ h :: B ∧ h ∉ A ∧ h ∉ B := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hh
  refine ⟨A, B, rfl, fun e => ?_, (List.nodup_cons.mp hnd.of_append_right).1⟩
  exact List.disjoint_of_nodup_append hnd e List.mem_cons_self

/-- The elements after a replacement. -/
theorem mem_replaceEnd {h : α} {l ls : List α} {x : α} :
    x ∈ replaceEnd h l ls ↔ (x ∈ ls ∧ x ≠ h) ∨ (h ∈ ls ∧ x ∈ l) := by
  unfold replaceEnd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_cases e : y = h
    · rw [if_pos e] at hxy
      exact Or.inr ⟨e ▸ hy, hxy⟩
    · rw [if_neg e, List.mem_singleton] at hxy
      exact Or.inl ⟨hxy ▸ hy, hxy ▸ e⟩
  · rintro (⟨hx, hxh⟩ | ⟨hh, hx⟩)
    · exact ⟨x, hx, by rw [if_neg hxh]; exact List.mem_singleton_self x⟩
    · exact ⟨h, hh, by rw [if_pos rfl]; exact hx⟩

/-- Reordering the replacing list reorders the result. -/
theorem replaceEnd_perm_of_perm (h : α) {l l' : List α} (hl : l.Perm l') (ls : List α) :
    (replaceEnd h l ls).Perm (replaceEnd h l' ls) := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons x t ih =>
    rw [replaceEnd_cons, replaceEnd_cons]
    split_ifs
    · exact hl.append ih
    · exact ih.cons x

/-- Replacements of two different elements commute. -/
theorem replaceEnd_comm {h h' : α} {l l' : List α} (hne : h ≠ h') (hl : h' ∉ l) (hl' : h ∉ l')
    (ls : List α) :
    replaceEnd h' l' (replaceEnd h l ls) = replaceEnd h l (replaceEnd h' l' ls) := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    rw [replaceEnd_cons, replaceEnd_cons, replaceEnd_append, replaceEnd_append, ih]
    congr 1
    by_cases e : x = h
    · subst e
      rw [if_pos rfl, if_neg hne, replaceEnd_of_notMem l' hl]
      simp [replaceEnd]
    · rw [if_neg e]
      by_cases e' : x = h'
      · subst e'
        rw [if_pos rfl, replaceEnd_of_notMem l hl']
        simp [replaceEnd]
      · rw [if_neg e', replaceEnd_of_notMem l' (by simpa using Ne.symm e'),
          replaceEnd_of_notMem l (by simpa using Ne.symm e)]

/-- A replacement inside a replacing list. -/
theorem replaceEnd_replaceEnd {h h' : α} {l l' : List α} {ls : List α} (hls : h' ∉ ls) :
    replaceEnd h' l' (replaceEnd h l ls) = replaceEnd h (replaceEnd h' l' l) ls := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    rw [replaceEnd_cons, replaceEnd_cons, replaceEnd_append,
      ih fun e => hls (List.mem_cons_of_mem _ e)]
    congr 1
    split_ifs
    · rfl
    · exact replaceEnd_of_notMem l' (by simpa using fun e : h' = x => hls (e ▸ List.mem_cons_self))

/-- An injective map commutes with replacing. -/
theorem map_replaceEnd {φ : α → β} (hφ : Function.Injective φ) (h : α) (l ls : List α) :
    (replaceEnd h l ls).map φ = replaceEnd (φ h) (l.map φ) (ls.map φ) := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    rw [replaceEnd_cons, List.map_append, ih, List.map_cons, replaceEnd_cons]
    congr 1
    by_cases e : x = h
    · rw [if_pos e, if_pos (congrArg φ e)]
    · rw [if_neg e, if_neg (hφ.ne e)]
      rfl

/-- Replacing respects rotations. -/
theorem isRotated_replaceEnd (h : α) (l : List α) {ls ls' : List α} (hr : ls ~r ls') :
    replaceEnd h l ls ~r replaceEnd h l ls' := by
  obtain ⟨n, rfl⟩ := hr
  rw [List.rotate_eq_drop_append_take_mod, replaceEnd_append]
  conv_lhs => rw [← List.take_append_drop (n % ls.length) ls, replaceEnd_append]
  exact List.isRotated_append

/-- Replacing an end of a list without repetitions by new elements without repetitions gives a
list without repetitions. -/
theorem nodup_replaceEnd {h : α} {l ls : List α} (hnd : ls.Nodup) (hl : l.Nodup)
    (hd : ∀ x ∈ l, x ∉ ls) : (replaceEnd h l ls).Nodup := by
  by_cases hh : h ∈ ls
  · obtain ⟨A, B, rfl, hA, hB⟩ := exists_split_of_mem hnd hh
    rw [replaceEnd_eq_append l hA hB, List.append_assoc]
    have h1 : (A ++ B).Nodup := (List.nodup_middle.mp hnd).of_cons
    have h2 : (l ++ (A ++ B)).Nodup := hl.append h1 fun x hx hx' =>
      hd x hx (by
        rcases List.mem_append.mp hx' with e | e
        · exact List.mem_append_left _ e
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ e))
    refine (List.Perm.nodup_iff ?_).mpr h2
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right B
  · rw [replaceEnd_of_notMem l hh]
    exact hnd

end replaceEnd

namespace Diagram

variable {V L : Type*} (G : Diagram V L)

/-- A half-edge is live for a set of vertices `R` and a list of ends `ls` when it is one of the
ends or sits at a vertex of `R`. -/
def IsLive (R : Finset V) (ls : List (HalfEdge V L)) (x : HalfEdge V L) : Prop :=
  x ∈ ls ∨ ∃ s : V × Fin 3, s.1 ∈ R ∧ x = Sum.inl s

/-- The live half-edges of a set of vertices and a list of ends are closed under the edges. -/
def IsLiveClosed (R : Finset V) (ls : List (HalfEdge V L)) : Prop :=
  ∀ x, IsLive R ls x → IsLive R ls (G.pair x)

/-- A state: the ends are listed without repetition, none of them sits at a vertex that is still
to be resolved, and the live half-edges are closed under the edges. -/
structure IsState (R : Finset V) (ls : List (HalfEdge V L)) : Prop where
  /-- The ends are listed once. -/
  nodup : ls.Nodup
  /-- No end sits at a vertex still to be resolved. -/
  notMem : ∀ s : V × Fin 3, s.1 ∈ R → Sum.inl s ∉ ls
  /-- The live half-edges are closed under the edges. -/
  closed : G.IsLiveClosed R ls

/-- A site of a state: a slot of a vertex still to be resolved whose edge leads to an end. -/
def IsSite (R : Finset V) (ls : List (HalfEdge V L)) (s : V × Fin 3) : Prop :=
  s.1 ∈ R ∧ G.pair (Sum.inl s) ∈ ls

variable {G}

/-- Sites depend only on the set of ends. -/
theorem IsSite.of_mem_iff {R : Finset V} {ls ls' : List (HalfEdge V L)} {s : V × Fin 3}
    (hs : G.IsSite R ls s) (h : ∀ x, x ∈ ls ↔ x ∈ ls') : G.IsSite R ls' s :=
  ⟨hs.1, (h _).mp hs.2⟩

/-- Being closed depends only on the set of ends. -/
theorem IsLiveClosed.of_mem_iff {R : Finset V} {ls ls' : List (HalfEdge V L)}
    (hs : G.IsLiveClosed R ls) (h : ∀ x, x ∈ ls ↔ x ∈ ls') : G.IsLiveClosed R ls' := by
  intro x hx
  exact (hs x (hx.imp_left (h x).mpr)).imp_left (h _).mp

/-- States are preserved by reordering the ends. -/
theorem IsState.perm {R : Finset V} {ls ls' : List (HalfEdge V L)} (hS : G.IsState R ls)
    (h : ls.Perm ls') : G.IsState R ls' :=
  ⟨h.nodup_iff.mp hS.nodup, fun s hs hm => hS.notMem s hs (h.mem_iff.mpr hm),
    hS.closed.of_mem_iff fun _ => h.mem_iff⟩

variable (G)

/-- The two new ends of a site, in the order of the first term of its STU relation. -/
abbrev newEnds (s : V × Fin 3) : List (HalfEdge V L) :=
  [Sum.inl (s.1, s.2 + 2), Sum.inl (s.1, s.2 + 1)]

/-- The slots following a slot differ from it and from each other. -/
theorem fin_three_add_ne (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by
  revert i; decide

/-- The three slots, named from one of them. -/
theorem fin_three_cases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  revert i j; decide

/-- The new ends of a site are the other two slots of its vertex. -/
theorem mem_newEnds {s : V × Fin 3} {x : HalfEdge V L} :
    x ∈ newEnds s ↔ ∃ j, j ≠ s.2 ∧ x = Sum.inl (s.1, j) := by
  simp only [newEnds, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, (fin_three_add_ne s.2).2.1, rfl⟩
    · exact ⟨_, (fin_three_add_ne s.2).1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rcases fin_three_cases s.2 j with e | e | e
    · exact absurd e hj
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e])

variable [DecidableEq V] [DecidableEq L]
variable {G}

/-- Resolving a site turns the live half-edges into the same without the two halves of the edge
of the site. -/
theorem isLive_resolve_iff {R : Finset V} {ls : List (HalfEdge V L)} {s : V × Fin 3}
    (hv : s.1 ∈ R) (hh : G.pair (Sum.inl s) ∈ ls) (hn : ∀ t : V × Fin 3, t.1 ∈ R → Sum.inl t ∉ ls)
    {x : HalfEdge V L} :
    IsLive (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s) ls) x ↔
      IsLive R ls x ∧ x ≠ G.pair (Sum.inl s) ∧ x ≠ Sum.inl s := by
  unfold IsLive
  rw [mem_replaceEnd, mem_newEnds]
  constructor
  · rintro ((⟨hx, hxh⟩ | ⟨-, j, hj, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl hx, hxh, fun e => hn s hv (e ▸ hx)⟩
    · refine ⟨Or.inr ⟨(s.1, j), hv, rfl⟩, fun e => hn (s.1, j) hv (e ▸ hh), fun e => hj ?_⟩
      exact congrArg Prod.snd (Sum.inl_injective e)
    · obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
      refine ⟨Or.inr ⟨t, ht, rfl⟩, fun e => hn t ht (e ▸ hh), fun e => hne ?_⟩
      exact congrArg Prod.fst (Sum.inl_injective e)
  · rintro ⟨hx | ⟨t, ht, rfl⟩, hxh, hxs⟩
    · exact Or.inl (Or.inl ⟨hx, hxh⟩)
    · by_cases e : t.1 = s.1
      · refine Or.inl (Or.inr ⟨hh, t.2, fun e' => hxs ?_, by rw [← e]⟩)
        rw [Prod.ext e e']
      · exact Or.inr ⟨t, Finset.mem_erase.mpr ⟨e, ht⟩, rfl⟩

/-- Resolving a site keeps the live half-edges closed under the edges. -/
theorem IsLiveClosed.resolve {R : Finset V} {ls : List (HalfEdge V L)} {s : V × Fin 3}
    (hc : G.IsLiveClosed R ls) (hv : s.1 ∈ R) (hh : G.pair (Sum.inl s) ∈ ls)
    (hn : ∀ t : V × Fin 3, t.1 ∈ R → Sum.inl t ∉ ls) :
    G.IsLiveClosed (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s) ls) := by
  intro x hx
  rw [isLive_resolve_iff hv hh hn] at hx ⊢
  refine ⟨hc x hx.1, fun e => hx.2.2 (G.pair_injective e), fun e => hx.2.1 ?_⟩
  rw [← e, G.pair_pair]

omit [DecidableEq V] [DecidableEq L] in
/-- The two new ends differ. -/
theorem nodup_newEnds (s : V × Fin 3) : (newEnds s : List (HalfEdge V L)).Nodup := by
  simp [newEnds, (fin_three_add_ne s.2).2.2]

/-- Resolving a site gives a state. -/
theorem IsState.resolve {R : Finset V} {ls : List (HalfEdge V L)} {s : V × Fin 3}
    (hS : G.IsState R ls) (hs : G.IsSite R ls s) :
    G.IsState (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s) ls) := by
  refine ⟨nodup_replaceEnd hS.nodup (nodup_newEnds s) ?_, ?_,
    hS.closed.resolve hs.1 hs.2 hS.notMem⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_newEnds.mp hx
    exact hS.notMem (s.1, j) hs.1
  · intro t ht hm
    obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
    rcases mem_replaceEnd.mp hm with ⟨hm, -⟩ | ⟨-, hm⟩
    · exact hS.notMem t ht' hm
    · obtain ⟨j, -, e⟩ := mem_newEnds.mp hm
      have e' : t = (s.1, j) := Sum.inl_injective e
      exact hne (by rw [e'])

/-- Resolving a site, with its two new ends in the other order, gives a state. -/
theorem IsState.resolve_reverse {R : Finset V} {ls : List (HalfEdge V L)} {s : V × Fin 3}
    (hS : G.IsState R ls) (hs : G.IsSite R ls s) :
    G.IsState (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s).reverse ls) :=
  (hS.resolve hs).perm (replaceEnd_perm_of_perm _ (List.reverse_perm _).symm _)

variable (G)

/-- A name of the edge through a half-edge. -/
def edgeName (x : HalfEdge V L) : ℕ :=
  haveI := G.finite_halfEdge
  min (Finite.equivFin (HalfEdge V L) x : ℕ) (Finite.equivFin (HalfEdge V L) (G.pair x) : ℕ)

omit [DecidableEq V] [DecidableEq L] in
/-- Two half-edges have the same name exactly when they are halves of one edge. -/
theorem edgeName_eq_iff (x y : HalfEdge V L) :
    G.edgeName x = G.edgeName y ↔ y = x ∨ y = G.pair x := by
  have := G.finite_halfEdge
  constructor
  · intro h
    unfold edgeName at h
    have key : ∀ a b : HalfEdge V L,
        (Finite.equivFin (HalfEdge V L) a : ℕ) = Finite.equivFin (HalfEdge V L) b → a = b :=
      fun a b e => (Finite.equivFin _).injective (Fin.ext e)
    rcases min_choice (Finite.equivFin (HalfEdge V L) x : ℕ)
        (Finite.equivFin (HalfEdge V L) (G.pair x) : ℕ) with e | e <;>
      rcases min_choice (Finite.equivFin (HalfEdge V L) y : ℕ)
        (Finite.equivFin (HalfEdge V L) (G.pair y) : ℕ) with e' | e' <;>
      rw [e, e'] at h <;> have h' := key _ _ h
    · exact Or.inl h'.symm
    · exact Or.inr (by rw [h', G.pair_pair])
    · exact Or.inr h'.symm
    · exact Or.inl (G.pair_injective h').symm
  · rintro (rfl | rfl)
    · rfl
    · unfold edgeName
      rw [G.pair_pair, min_comm]

variable {k : Type*} [CommRing k]

omit [DecidableEq V] [DecidableEq L] in
/-- A naming of the chords through a closed list of ends gives a Gauss code. -/
theorem isCode_map_of_closed [DecidableEq (HalfEdge V L)] {ls : List (HalfEdge V L)}
    (hnd : ls.Nodup) (hc : ∀ x ∈ ls, G.pair x ∈ ls) {c : HalfEdge V L → ℕ}
    (hk : ∀ x ∈ ls, ∀ y ∈ ls, (c x = c y ↔ y = x ∨ y = G.pair x)) :
    ∀ a ∈ ls.map c, (ls.map c).count a = 2 := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hpx : G.pair x ∈ ls.erase x :=
    (List.mem_erase_of_ne (G.pair_ne x)).mpr (hc x hx)
  have hperm : ls.Perm (x :: G.pair x :: (ls.erase x).erase (G.pair x)) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hpx).cons x)
  have hrest : c x ∉ ((ls.erase x).erase (G.pair x)).map c := by
    rw [List.mem_map]
    rintro ⟨y, hy, e⟩
    rw [(hnd.erase x).mem_erase_iff] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [hnd.mem_erase_iff] at hy2
    rcases (hk x hx y hy2.2).mp e.symm with e' | e'
    · exact hy2.1 e'
    · exact hy1 e'
  rw [(hperm.map c).count_eq, List.map_cons, List.map_cons,
    ← (hk x hx _ (hc x hx)).mpr (Or.inr rfl), List.count_cons_self, List.count_cons_self,
    List.count_eq_zero_of_not_mem hrest]

variable (k)

/-- The class of the chord diagram read along a list of ends. -/
def chordWord (ls : List (HalfEdge V L)) : Space k 1 :=
  Space.ofWords k fun _ => ls.map G.edgeName

omit [DecidableEq V] [DecidableEq L] in
/-- Every naming of the edges through the ends gives the class of the chord diagram. -/
theorem chordWord_eq {ls : List (HalfEdge V L)} {c : HalfEdge V L → ℕ}
    (hk : ∀ x ∈ ls, ∀ y ∈ ls, (c x = c y ↔ y = x ∨ y = G.pair x)) :
    Space.ofWords k (fun _ : Fin 1 => ls.map c) = G.chordWord k ls := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ, ∀ x ∈ ls, h (G.edgeName x) = c x :=
    ⟨fun z => if e : ∃ x ∈ ls, G.edgeName x = z then c e.choose else 0, fun x hx => by
      have e : ∃ y ∈ ls, G.edgeName y = G.edgeName x := ⟨x, hx, rfl⟩
      change (if e : ∃ y ∈ ls, G.edgeName y = G.edgeName x then c e.choose else 0) = c x
      rw [dif_pos e]
      exact (hk _ e.choose_spec.1 x hx).mpr
        ((G.edgeName_eq_iff _ _).mp e.choose_spec.2)⟩
  have e : (fun _ : Fin 1 => ls.map c) = fun _ : Fin 1 => (ls.map G.edgeName).map h := by
    funext _
    rw [List.map_map]
    exact List.map_congr_left fun x hx => (hh x hx).symm
  rw [e]
  refine Space.ofWords_map k (fun _ : Fin 1 => ls.map G.edgeName) h fun a ha b hb hab => ?_
  rw [flat_fin_one, List.mem_map] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [hh x hx, hh y hy] at hab
  exact (G.edgeName_eq_iff x y).mpr ((hk x hx y hy).mp hab)

/-- The value of a state, by induction on the number of vertices left: the STU relation at one
site, the class of the chord diagram when no vertex is left, and `0` when there are vertices
left but no site. -/
def resolveAux : ℕ → Finset V → List (HalfEdge V L) → Space k 1
  | 0, R, ls => if R = ∅ then G.chordWord k ls else 0
  | n + 1, R, ls =>
    open scoped Classical in
    if h : ∃ s, G.IsSite R ls s then
      resolveAux n (R.erase h.choose.1)
          (replaceEnd (G.pair (Sum.inl h.choose)) (newEnds h.choose) ls)
        - resolveAux n (R.erase h.choose.1)
          (replaceEnd (G.pair (Sum.inl h.choose)) (newEnds h.choose).reverse ls)
    else if R = ∅ then G.chordWord k ls else 0

/-- The value of a state. -/
def resolve (R : Finset V) (ls : List (HalfEdge V L)) : Space k 1 :=
  G.resolveAux k R.card R ls

/-- The STU relation at a site, between values of states. -/
def resolveAt (R : Finset V) (ls : List (HalfEdge V L)) (s : V × Fin 3) : Space k 1 :=
  G.resolve k (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s) ls)
    - G.resolve k (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s).reverse ls)

/-- With no vertex left the value is the class of the chord diagram. -/
theorem resolve_empty (ls : List (HalfEdge V L)) : G.resolve k ∅ ls = G.chordWord k ls := by
  simp [resolve, resolveAux]

/-- Without a site and with vertices left the value is zero. -/
theorem resolve_eq_zero {R : Finset V} {ls : List (HalfEdge V L)} (hR : R ≠ ∅)
    (h : ∀ s, ¬ G.IsSite R ls s) : G.resolve k R ls = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, R.card = n + 1 :=
    ⟨R.card - 1, by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR); omega⟩
  rw [resolve, hn, resolveAux, dif_neg (not_exists.mpr h), if_neg hR]

/-- With a site the value is the STU relation at one of them. -/
theorem exists_resolve_eq_resolveAt {R : Finset V} {ls : List (HalfEdge V L)}
    (h : ∃ s, G.IsSite R ls s) :
    ∃ s, G.IsSite R ls s ∧ G.resolve k R ls = G.resolveAt k R ls s := by
  classical
  have hmem := h.choose_spec.1
  obtain ⟨n, hn⟩ : ∃ n, R.card = n + 1 :=
    ⟨R.card - 1, by have := Finset.card_pos.mpr ⟨_, hmem⟩; omega⟩
  refine ⟨h.choose, h.choose_spec, ?_⟩
  have hc : (R.erase h.choose.1).card = n := by
    rw [Finset.card_erase_of_mem hmem, hn]; rfl
  rw [resolve, hn, resolveAux, dif_pos h, resolveAt, resolve, resolve, hc]

/-- The value does not depend on the choice of site on states with at most `n` vertices left. -/
def IndependentUpTo (n : ℕ) : Prop :=
  ∀ R ls, R.card ≤ n → G.IsState R ls → ∀ s, G.IsSite R ls s →
    G.resolve k R ls = G.resolveAt k R ls s

end Diagram

end Jacobi
