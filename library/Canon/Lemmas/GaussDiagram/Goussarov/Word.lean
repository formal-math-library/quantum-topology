import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.Perm.Basic

/-!
# Words of long Gauss diagrams with chords

A long Gauss diagram with arrows and signed chords is handled as the word of its points in the
order of the line: every point has the name of its arrow or chord, says whether it is a head, a
tail or the end of a chord, and carries the sign.  Two words differing by a permutation of the
names stand for the same diagram.

## Main definitions

* `GaussWord.IsValid`: every name occurs at two points, which fit together.
* `GaussWord.drop`: deletion of a set of arrows or chords.
* `GaussWord.flip`, `GaussWord.toChord`: the two terms of the Vassiliev skein relation at an arrow.
* `GaussWord.FirstLeft`, `GaussWord.Pair`: leftward arrows and prohibited pairs.
-/

namespace GaussWord

/-- A point of a long Gauss diagram with chords: the name of its arrow or chord, `some true` for a
head, `some false` for a tail and `none` for the end of a chord, and the sign. -/
structure Pt where
  /-- The name of the arrow or chord. -/
  name : ℕ
  /-- Head, tail, or end of a chord. -/
  kind : Option Bool
  /-- The sign. -/
  sign : ℤˣ

instance : DecidableEq Pt := fun x y =>
  decidable_of_iff (x.name = y.name ∧ x.kind = y.kind ∧ x.sign = y.sign)
    ⟨fun ⟨a, b, c⟩ => by cases x; cases y; simp_all, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Every name of a valid word occurs at exactly two points, a head and a tail or two ends of a
chord, with one sign. -/
def IsValid (w : List Pt) : Prop :=
  ∀ x ∈ w, ∃ u v : Pt, w.filter (fun p => p.name = x.name) = [u, v] ∧
    u.sign = v.sign ∧ u.kind = v.kind.map (!·)

/-- The names of a word. -/
def names (w : List Pt) : Finset ℕ := (w.map Pt.name).toFinset

/-- The names of the arrows of a word. -/
def arr (w : List Pt) : Finset ℕ := names (w.filter fun p => p.kind.isSome)

/-- The names of the chords of a word. -/
def chd (w : List Pt) : Finset ℕ := names (w.filter fun p => p.kind.isNone)

/-- The names of a word are the names of its points. -/
theorem mem_names {w : List Pt} {a : ℕ} : a ∈ names w ↔ ∃ x ∈ w, x.name = a := by
  simp [names]

/-- The names of a concatenation. -/
theorem names_append (w w' : List Pt) : names (w ++ w') = names w ∪ names w' := by
  simp [names, List.toFinset_append]

/-- The name of a point is a name of the word. -/
theorem name_mem_names {w : List Pt} {x : Pt} (h : x ∈ w) : x.name ∈ names w :=
  mem_names.2 ⟨x, h, rfl⟩

/-- The arrows of a word. -/
theorem mem_arr {w : List Pt} {a : ℕ} :
    a ∈ arr w ↔ ∃ x ∈ w, x.kind ≠ none ∧ x.name = a := by
  simp [arr, mem_names, Option.isSome_iff_ne_none, and_assoc]

/-- The chords of a word. -/
theorem mem_chd {w : List Pt} {a : ℕ} :
    a ∈ chd w ↔ ∃ x ∈ w, x.kind = none ∧ x.name = a := by
  simp [chd, mem_names, and_assoc]

/-- Every name belongs to an arrow or a chord. -/
theorem names_eq_arr_union_chd (w : List Pt) : names w = arr w ∪ chd w := by
  ext a
  simp only [Finset.mem_union, mem_arr, mem_chd, mem_names]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h : x.kind = none
    · exact .inr ⟨x, hx, h, rfl⟩
    · exact .inl ⟨x, hx, h, rfl⟩
  · rintro (⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩) <;> exact ⟨x, hx, rfl⟩

/-- The two points of one name in a valid word are of one sort. -/
theorem IsValid.kind_none_iff {w : List Pt} (hw : IsValid w) {x y : Pt} (hx : x ∈ w)
    (hy : y ∈ w) (h : x.name = y.name) : x.kind = none ↔ y.kind = none := by
  obtain ⟨u, v, huv, -, hk⟩ := hw x hx
  have hx' : x ∈ [u, v] := huv ▸ List.mem_filter.2 ⟨hx, by simp⟩
  have hy' : y ∈ [u, v] := huv ▸ List.mem_filter.2 ⟨hy, by simp [h]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [hk]

/-- Two points of one name in a valid word have one sign. -/
theorem IsValid.sign_eq {w : List Pt} (hw : IsValid w) {x y : Pt} (hx : x ∈ w)
    (hy : y ∈ w) (h : x.name = y.name) : x.sign = y.sign := by
  obtain ⟨u, v, huv, hs, -⟩ := hw x hx
  have hx' : x ∈ [u, v] := huv ▸ List.mem_filter.2 ⟨hx, by simp⟩
  have hy' : y ∈ [u, v] := huv ▸ List.mem_filter.2 ⟨hy, by simp [h]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [hs]

/-- In a valid word no name is both an arrow and a chord. -/
theorem IsValid.disjoint_arr_chd {w : List Pt} (hw : IsValid w) :
    Disjoint (arr w) (chd w) := by
  rw [Finset.disjoint_left]
  intro a ha hc
  obtain ⟨x, hx, hxk, rfl⟩ := mem_arr.1 ha
  obtain ⟨y, hy, hyk, h⟩ := mem_chd.1 hc
  exact hxk ((hw.kind_none_iff hx hy h.symm).2 hyk)

/-- In a valid word the names are counted by arrows and chords. -/
theorem IsValid.card_names {w : List Pt} (hw : IsValid w) :
    (names w).card = (arr w).card + (chd w).card := by
  rw [names_eq_arr_union_chd, Finset.card_union_of_disjoint hw.disjoint_arr_chd]

/-- The word without the points of the names in `T`. -/
def drop (w : List Pt) (T : Finset ℕ) : List Pt := w.filter fun p => p.name ∉ T

/-- The points left by a deletion. -/
theorem mem_drop {w : List Pt} {T : Finset ℕ} {x : Pt} :
    x ∈ drop w T ↔ x ∈ w ∧ x.name ∉ T := by
  simp [drop]

/-- Deleting nothing changes nothing. -/
@[simp]
theorem drop_empty (w : List Pt) : drop w ∅ = w := by simp [drop]

/-- Two deletions are one deletion. -/
theorem drop_drop (w : List Pt) (S T : Finset ℕ) : drop (drop w S) T = drop w (S ∪ T) := by
  simp only [drop, List.filter_filter]
  exact List.filter_congr fun p _ => by simp [Bool.and_comm]

/-- Deletion in a concatenation. -/
theorem drop_append (u v : List Pt) (T : Finset ℕ) :
    drop (u ++ v) T = drop u T ++ drop v T := by
  simp [drop]

/-- Deletion keeps a point of another name. -/
theorem drop_cons_of_not_mem (x : Pt) (v : List Pt) {T : Finset ℕ} (h : x.name ∉ T) :
    drop (x :: v) T = x :: drop v T := by
  simp [drop, h]

/-- Deletion removes a point of a deleted name. -/
theorem drop_cons_of_mem (x : Pt) (v : List Pt) {T : Finset ℕ} (h : x.name ∈ T) :
    drop (x :: v) T = drop v T := by
  simp [drop, h]

/-- The names left by a deletion. -/
theorem names_drop (w : List Pt) (T : Finset ℕ) : names (drop w T) = names w \ T := by
  ext a
  simp only [mem_names, mem_drop, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hx, hT⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hT⟩
  · rintro ⟨⟨x, hx, rfl⟩, hT⟩
    exact ⟨x, ⟨hx, hT⟩, rfl⟩

/-- The arrows left by a deletion. -/
theorem arr_drop (w : List Pt) (T : Finset ℕ) : arr (drop w T) = arr w \ T := by
  ext a
  simp only [mem_arr, mem_drop, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hx, hT⟩, hk, rfl⟩
    exact ⟨⟨x, hx, hk, rfl⟩, hT⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, hT⟩
    exact ⟨x, ⟨hx, hT⟩, hk, rfl⟩

/-- The chords left by a deletion. -/
theorem chd_drop (w : List Pt) (T : Finset ℕ) : chd (drop w T) = chd w \ T := by
  ext a
  simp only [mem_chd, mem_drop, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hx, hT⟩, hk, rfl⟩
    exact ⟨⟨x, hx, hk, rfl⟩, hT⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, hT⟩
    exact ⟨x, ⟨hx, hT⟩, hk, rfl⟩

/-- Deletion keeps validity. -/
theorem IsValid.drop {w : List Pt} (hw : IsValid w) (T : Finset ℕ) :
    IsValid (drop w T) := by
  intro x hx
  obtain ⟨hx, hT⟩ := mem_drop.1 hx
  obtain ⟨u, v, h, h'⟩ := hw x hx
  refine ⟨u, v, ?_, h'⟩
  rw [← h, GaussWord.drop, List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  by_cases hp : p.name = x.name <;> simp [hp, hT]

/-- A map of points that keeps the names keeps validity if it keeps the fit of the two points of
each name. -/
theorem IsValid.map_of_name {w : List Pt} (hw : IsValid w) (f : Pt → Pt)
    (hn : ∀ p, (f p).name = p.name)
    (hf : ∀ u v : Pt, u.name = v.name → u.sign = v.sign → u.kind = v.kind.map (!·) →
      (f u).sign = (f v).sign ∧ (f u).kind = (f v).kind.map (!·)) :
    IsValid (w.map f) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨u, v, h, hs, hk⟩ := hw p hp
  have hm : ∀ z ∈ [u, v], z.name = p.name := fun z hz => by
    rw [← h] at hz; exact of_decide_eq_true (List.mem_filter.1 hz).2
  have hu : u.name = p.name := hm u (by simp)
  have hv : v.name = p.name := hm v (by simp)
  refine ⟨f u, f v, ?_, hf u v (hu.trans hv.symm) hs hk⟩
  rw [List.filter_map]
  simp only [Function.comp_def, hn, h, List.map_cons, List.map_nil]

/-- The arrow `a` turned round: direction and sign are changed. -/
def flipPt (a : ℕ) (p : Pt) : Pt :=
  if p.name = a then ⟨p.name, p.kind.map (!·), -p.sign⟩ else p

/-- The word with the arrow `a` turned round. -/
def flip (a : ℕ) (w : List Pt) : List Pt := w.map (flipPt a)

/-- A leftward arrow made into a chord: the sign of the chord is opposite to that of the arrow,
since the positive resolution passes the overcrossing first exactly if it is the other one. -/
def chordPt (a : ℕ) (p : Pt) : Pt :=
  if p.name = a then ⟨p.name, none, -p.sign⟩ else p

/-- The word with the leftward arrow `a` made into a chord. -/
def toChord (a : ℕ) (w : List Pt) : List Pt := w.map (chordPt a)

/-- Turning round keeps the names. -/
@[simp]
theorem flipPt_name (a : ℕ) (p : Pt) : (flipPt a p).name = p.name := by
  unfold flipPt; split <;> rfl

/-- Making a chord keeps the names. -/
@[simp]
theorem chordPt_name (a : ℕ) (p : Pt) : (chordPt a p).name = p.name := by
  unfold chordPt; split <;> rfl

/-- Turning an arrow round keeps the other points. -/
theorem flipPt_of_ne {a : ℕ} {p : Pt} (h : p.name ≠ a) : flipPt a p = p := if_neg h

/-- Making a chord keeps the other points. -/
theorem chordPt_of_ne {a : ℕ} {p : Pt} (h : p.name ≠ a) : chordPt a p = p := if_neg h

/-- Turning round keeps the ends of chords. -/
theorem flipPt_kind_none_iff (a : ℕ) (p : Pt) :
    (flipPt a p).kind = none ↔ p.kind = none := by
  unfold flipPt; split <;> simp

/-- Turning round keeps validity. -/
theorem IsValid.flip {w : List Pt} (hw : IsValid w) (a : ℕ) : IsValid (flip a w) :=
  hw.map_of_name _ (flipPt_name a) fun u v hn hs hk => by
    by_cases h : v.name = a
    · simp [flipPt, hn, h, hs, hk]
    · simp [flipPt, hn, h, hs, hk]

/-- Making a chord keeps validity. -/
theorem IsValid.toChord {w : List Pt} (hw : IsValid w) (a : ℕ) : IsValid (toChord a w) :=
  hw.map_of_name _ (chordPt_name a) fun u v hn hs hk => by
    by_cases h : v.name = a
    · simp [chordPt, hn, h, hs]
    · simp [chordPt, hn, h, hs, hk]

/-- Deletion commutes with turning round. -/
theorem drop_flip (a : ℕ) (w : List Pt) (T : Finset ℕ) :
    drop (flip a w) T = flip a (drop w T) := by
  simp [drop, flip, List.filter_map, Function.comp_def]

/-- Deletion commutes with making a chord. -/
theorem drop_toChord (a : ℕ) (w : List Pt) (T : Finset ℕ) :
    drop (toChord a w) T = toChord a (drop w T) := by
  simp [drop, toChord, List.filter_map, Function.comp_def]

/-- Turning an absent arrow round changes nothing. -/
theorem flip_of_not_mem {a : ℕ} {w : List Pt} (h : a ∉ names w) : flip a w = w := by
  rw [flip]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun p hp => flipPt_of_ne fun e => h (e ▸ name_mem_names hp)

/-- Turning round keeps the set of names. -/
theorem names_flip (a : ℕ) (w : List Pt) : names (flip a w) = names w := by
  simp [names, flip, Function.comp_def]

/-- Making a chord keeps the set of names. -/
theorem names_toChord (a : ℕ) (w : List Pt) : names (toChord a w) = names w := by
  simp [names, toChord, Function.comp_def]

/-- Turning round keeps the set of arrows. -/
theorem arr_flip (a : ℕ) (w : List Pt) : arr (flip a w) = arr w := by
  ext b
  simp only [mem_arr, flip, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk, rfl⟩
    exact ⟨p, hp, fun h => hk ((flipPt_kind_none_iff a p).2 h), (flipPt_name a p).symm⟩
  · rintro ⟨p, hp, hk, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, fun h => hk ((flipPt_kind_none_iff a p).1 h), flipPt_name a p⟩

/-- Turning round keeps the set of chords. -/
theorem chd_flip (a : ℕ) (w : List Pt) : chd (flip a w) = chd w := by
  ext b
  simp only [mem_chd, flip, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk, rfl⟩
    exact ⟨p, hp, (flipPt_kind_none_iff a p).1 hk, (flipPt_name a p).symm⟩
  · rintro ⟨p, hp, hk, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (flipPt_kind_none_iff a p).2 hk, flipPt_name a p⟩

/-- Making a chord removes its arrow. -/
theorem arr_toChord {a : ℕ} (w : List Pt) : arr (toChord a w) = (arr w).erase a := by
  ext b
  simp only [mem_arr, Finset.mem_erase, toChord, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk, rfl⟩
    by_cases h : p.name = a
    · simp [chordPt, h] at hk
    · rw [chordPt_of_ne h] at hk ⊢
      exact ⟨h, p, hp, hk, rfl⟩
  · rintro ⟨h, p, hp, hk, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by rwa [chordPt_of_ne h], chordPt_name a p⟩

/-- Making a chord adds its name to the chords. -/
theorem chd_toChord {a : ℕ} {w : List Pt} (ha : a ∈ names w) :
    chd (toChord a w) = insert a (chd w) := by
  ext b
  simp only [mem_chd, Finset.mem_insert, toChord, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hk, rfl⟩
    by_cases h : p.name = a
    · exact .inl (by simp [h])
    · rw [chordPt_of_ne h] at hk ⊢
      exact .inr ⟨p, hp, hk, rfl⟩
  · rintro (rfl | ⟨p, hp, hk, rfl⟩)
    · obtain ⟨p, hp, hpa⟩ := mem_names.1 ha
      exact ⟨_, ⟨p, hp, rfl⟩, by simp [chordPt, hpa], (chordPt_name b p).trans hpa⟩
    · refine ⟨_, ⟨p, hp, rfl⟩, ?_, chordPt_name a p⟩
      by_cases h : p.name = a <;> simp [chordPt, h, hk]

/-- No first point of an arrow is a head. -/
def AllRight (w : List Pt) : Prop :=
  ∀ pre x post, w = pre ++ x :: post → x.kind = some true → x.name ∈ names pre

/-- The point `x` is the first point of the leftward arrow met first. -/
def FirstLeft (w : List Pt) (x : Pt) : Prop :=
  ∃ pre post, w = pre ++ x :: post ∧ x.kind = some true ∧ x.name ∉ names pre ∧ AllRight pre

/-- The word has a prohibited pair: a point of an arrow followed by the left end of a chord. -/
def Pair (w : List Pt) : Prop :=
  ∃ pre x y post, w = pre ++ x :: y :: post ∧ x.kind ≠ none ∧ y.kind = none ∧ y.name ∉ names pre

/-- `x`, `y` after `pre` is the prohibited pair met first. -/
def FirstPair (w : List Pt) (q : List Pt × Pt × Pt × List Pt) : Prop :=
  w = q.1 ++ q.2.1 :: q.2.2.1 :: q.2.2.2 ∧ q.2.1.kind ≠ none ∧ q.2.2.1.kind = none ∧
    q.2.2.1.name ∉ names q.1 ∧ ¬ Pair (q.1 ++ [q.2.1])

/-- All arrows point to the right and there is no prohibited pair. -/
def IsDescending (w : List Pt) : Prop := AllRight w ∧ ¬ Pair w

/-- A word with a leftward arrow has a first one. -/
theorem exists_firstLeft {w : List Pt} (h : ¬ AllRight w) : ∃ x, FirstLeft w x := by
  induction w using List.reverseRecOn with
  | nil => exact absurd (fun pre x post e _ => by simp at e) h
  | append_singleton u z ih =>
    by_cases hu : AllRight u
    · refine ⟨z, u, [], by simp, ?_⟩
      by_contra hz
      refine h fun pre x post e hk => ?_
      rcases List.eq_nil_or_concat post with rfl | ⟨post', z', rfl⟩
      · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
        obtain rfl : z = x := by simpa using e'
        by_contra hn
        exact hz ⟨hk, hn, hu⟩
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
        exact hu pre x post' (List.append_inj' e rfl).1 hk
    · obtain ⟨x, pre, post, e, h'⟩ := ih hu
      exact ⟨x, pre, post ++ [z], by simp [e], h'⟩

/-- The first leftward arrow points left. -/
theorem FirstLeft.not_allRight {w : List Pt} {x : Pt} (h : FirstLeft w x) : ¬ AllRight w := by
  obtain ⟨pre, post, e, hk, hn, -⟩ := h
  exact fun hw => hn (hw pre x post e hk)

/-- The first leftward arrow is in the word. -/
theorem FirstLeft.mem {w : List Pt} {x : Pt} (h : FirstLeft w x) : x ∈ w := by
  obtain ⟨pre, post, rfl, -⟩ := h
  simp

/-- The first leftward arrow is unique. -/
theorem FirstLeft.unique {w : List Pt} {x x' : Pt} (h : FirstLeft w x) (h' : FirstLeft w x') :
    x = x' := by
  obtain ⟨pre, post, e, hk, hn, hp⟩ := h
  obtain ⟨pre', post', e', hk', hn', hp'⟩ := h'
  rcases List.append_eq_append_iff.1 (e ▸ e') with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
  · cases t with
    | nil => simpa using (List.cons.inj ht').1
    | cons z t =>
      obtain ⟨rfl, -⟩ := List.cons.inj ht'
      exact absurd (hp' pre x t ht hk) hn
  · cases t with
    | nil => simpa using (List.cons.inj ht').1.symm
    | cons z t =>
      obtain ⟨rfl, -⟩ := List.cons.inj ht'
      exact absurd (hp pre' x' t ht hk') hn'

/-- Deleting arrows other than the first leftward one leaves it the first. -/
theorem FirstLeft.drop {w : List Pt} {x : Pt} (h : FirstLeft w x) {T : Finset ℕ}
    (hT : x.name ∉ T) : FirstLeft (drop w T) x := by
  obtain ⟨pre, post, rfl, hk, hn, hp⟩ := h
  refine ⟨GaussWord.drop pre T, GaussWord.drop post T, ?_, hk, ?_, ?_⟩
  · rw [drop_append, drop_cons_of_not_mem _ _ hT]
  · simp [names_drop, hn]
  · intro a z b e hz
    obtain ⟨A, B, rfl, hA, hB⟩ := List.filter_eq_append_iff.1 e
    obtain ⟨C, D, rfl, hC, hzT, hD⟩ := List.filter_eq_cons_iff.1 hB
    have := hp (A ++ C) z D (by simp) hz
    obtain ⟨p, hp', hpz⟩ := mem_names.1 this
    rcases List.mem_append.1 hp' with hp' | hp'
    · refine mem_names.2 ⟨p, ?_, hpz⟩
      rw [← hA]
      exact List.mem_filter.2 ⟨hp', by rw [hpz]; exact hzT⟩
    · exact absurd (by rw [hpz]; exact hzT) (hC p hp')

/-- Deletion keeps all arrows rightward. -/
theorem AllRight.drop {w : List Pt} (h : AllRight w) (T : Finset ℕ) : AllRight (drop w T) := by
  intro a z b e hz
  obtain ⟨A, B, rfl, hA, hB⟩ := List.filter_eq_append_iff.1 e
  obtain ⟨C, D, rfl, hC, hzT, hD⟩ := List.filter_eq_cons_iff.1 hB
  obtain ⟨p, hp', hpz⟩ := mem_names.1 (h (A ++ C) z D (by simp) hz)
  rcases List.mem_append.1 hp' with hp' | hp'
  · exact mem_names.2 ⟨p, hA ▸ List.mem_filter.2 ⟨hp', by rw [hpz]; exact hzT⟩, hpz⟩
  · exact absurd (by rw [hpz]; exact hzT) (hC p hp')

/-- A prohibited pair of an initial stretch is one of the word. -/
theorem Pair.append_right {u : List Pt} (h : Pair u) (v : List Pt) : Pair (u ++ v) := by
  obtain ⟨pre, x, y, post, rfl, h⟩ := h
  exact ⟨pre, x, y, post ++ v, by simp, h⟩

/-- A word with a prohibited pair has a first one. -/
theorem exists_firstPair {w : List Pt} (h : Pair w) : ∃ q, FirstPair w q := by
  induction w using List.reverseRecOn with
  | nil => obtain ⟨pre, x, y, post, e, -⟩ := h; simp at e
  | append_singleton u z ih =>
    by_cases hu : Pair u
    · obtain ⟨⟨pre, x, y, post⟩, e, h'⟩ := ih hu
      exact ⟨⟨pre, x, y, post ++ [z]⟩, by dsimp only at e; simp [e], h'⟩
    · obtain ⟨pre, x, y, post, e, hx, hy, hn⟩ := h
      rcases List.eq_nil_or_concat post with rfl | ⟨post', z', rfl⟩
      · have e1 : u ++ [z] = (pre ++ [x]) ++ [y] := by simp [e]
        obtain ⟨rfl, e'⟩ := List.append_inj' e1 rfl
        exact ⟨⟨pre, x, y, []⟩, e, hx, hy, hn, hu⟩
      · have e1 : u ++ [z] = (pre ++ x :: y :: post') ++ [z'] := by simp [e]
        exact absurd ⟨pre, x, y, post', (List.append_inj' e1 rfl).1, hx, hy, hn⟩ hu

/-- The first prohibited pair is a prohibited pair. -/
theorem FirstPair.pair {w : List Pt} {q : List Pt × Pt × Pt × List Pt} (h : FirstPair w q) :
    Pair w :=
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The first prohibited pair is unique. -/
theorem FirstPair.unique {w : List Pt} {q q' : List Pt × Pt × Pt × List Pt}
    (h : FirstPair w q) (h' : FirstPair w q') : q = q' := by
  obtain ⟨pre, x, y, post⟩ := q
  obtain ⟨pre', x', y', post'⟩ := q'
  obtain ⟨e, hx, hy, hn, hp⟩ := h
  obtain ⟨e', hx', hy', hn', hp'⟩ := h'
  dsimp only at *
  rcases List.append_eq_append_iff.1 (e ▸ e') with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
  · rcases t with _ | ⟨z, _ | ⟨z', t⟩⟩
    · simp_all
    · obtain ⟨rfl, ht''⟩ := List.cons.inj ht'
      obtain ⟨rfl, -⟩ := List.cons.inj ht''
      exact absurd ⟨pre, x, y, [], by simp [ht], hx, hy, hn⟩ hp'
    · obtain ⟨rfl, ht''⟩ := List.cons.inj ht'
      obtain ⟨rfl, -⟩ := List.cons.inj ht''
      exact absurd ⟨pre, x, y, t ++ [x'], by simp [ht], hx, hy, hn⟩ hp'
  · rcases t with _ | ⟨z, _ | ⟨z', t⟩⟩
    · simp_all
    · obtain ⟨rfl, ht''⟩ := List.cons.inj ht'
      obtain ⟨rfl, -⟩ := List.cons.inj ht''
      exact absurd ⟨pre', x', y', [], by simp [ht], hx', hy', hn'⟩ hp
    · obtain ⟨rfl, ht''⟩ := List.cons.inj ht'
      obtain ⟨rfl, -⟩ := List.cons.inj ht''
      exact absurd ⟨pre', x', y', t ++ [x], by simp [ht], hx', hy', hn'⟩ hp

/-- Deleting arrows creates no prohibited pair. -/
theorem pair_of_pair_drop {w : List Pt}
    (hw : ∀ p ∈ w, ∀ q ∈ w, p.name = q.name → (p.kind = none ↔ q.kind = none)) {T : Finset ℕ}
    (hT : Disjoint T (chd w)) (h : Pair (drop w T)) : Pair w := by
  obtain ⟨pre, x, y, post, e, hx, hy, hn⟩ := h
  obtain ⟨A, B, rfl, hA, hB⟩ := List.filter_eq_append_iff.1 e
  obtain ⟨C, B', rfl, hC, hxT, hB'⟩ := List.filter_eq_cons_iff.1 hB
  obtain ⟨D, E, rfl, hD, hyT, hE⟩ := List.filter_eq_cons_iff.1 hB'
  have hne : y.name ≠ x.name := fun e' =>
    hx ((hw y (by simp) x (by simp) e').1 hy)
  have hleft : ∀ z : List Pt, (∀ p ∈ z, p ∈ A ∨ p ∈ C ∨ p = x ∨ p ∈ D) → y.name ∉ names z := by
    intro z hz hmem
    obtain ⟨p, hp, hpy⟩ := mem_names.1 hmem
    rcases hz p hp with hp | hp | rfl | hp
    · exact hn (mem_names.2 ⟨p, hA ▸ List.mem_filter.2 ⟨hp, by rw [hpy]; exact hyT⟩, hpy⟩)
    · exact hC p hp (by rw [hpy]; exact hyT)
    · exact hne hpy.symm
    · exact hD p hp (by rw [hpy]; exact hyT)
  rcases List.eq_nil_or_concat D with rfl | ⟨D', z, rfl⟩
  · exact ⟨A ++ C, x, y, E, by simp, hx, hy, hleft _ (by simp; tauto)⟩
  · refine ⟨A ++ (C ++ [x]) ++ D', z, y, E, by simp, fun hzk => ?_, hy,
      hleft _ (by simp; tauto)⟩
    refine hD z (by simp) ?_
    simpa using Finset.disjoint_right.1 hT (mem_chd.2 ⟨z, by simp, hzk, rfl⟩)

end GaussWord
