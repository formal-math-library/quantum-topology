import Canon.ChordDiagram.Circles
import Canon.Lemmas.StrandChord.Monoid
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Gauss code of strands joined into circles

Circles run through the strands of a chord diagram.  The end points of the chords are met on them in
a certain order, and give a Gauss code when every strand is run through once.
-/

namespace Published2.ChordClosure

open StrandChord ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- The end points of the chords of `D` in the order in which they are met on a walk through
strands, `(s, true)` for the strand `s` upwards and `(s, false)` for the strand `s` downwards. -/
def ends (D : Diagram ι) (walk : List (ι × Bool)) : List (ι × ℕ) :=
  walk.flatMap fun x => (if x.2 then List.range (D.count x.1)
    else (List.range (D.count x.1)).reverse).map (Prod.mk x.1)

/-- The words of the circles: an end point is written as the place of the first end of its chord in
the list of all end points. -/
def word (D : Diagram ι) (walk : Fin k → List (ι × Bool)) (c : Fin k) : List ℕ :=
  (ends D (walk c)).map fun x =>
    (List.ofFn fun c => ends D (walk c)).flatten.findIdx fun y => x = y ∨ s(x, y) ∈ D.chords

theorem mem_ends {D : Diagram ι} {walk : List (ι × Bool)} {x : ι × ℕ} :
    x ∈ ends D walk ↔ x ∈ Raw.points D.chords ∧ x.1 ∈ walk.map Prod.fst := by
  obtain ⟨s, h⟩ := x
  rw [D.mem_points_iff, ends, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨t, up⟩, ht, hx⟩
    obtain ⟨h', hh, rfl, rfl⟩ : ∃ h', h' < D.count t ∧ t = s ∧ h' = h := by
      obtain ⟨h', hh, he⟩ := List.mem_map.1 hx
      refine ⟨h', ?_, congrArg Prod.fst he, congrArg Prod.snd he⟩
      split_ifs at hh <;> simpa using hh
    exact ⟨hh, _, ht, rfl⟩
  · rintro ⟨hh, ⟨t, up⟩, ht, rfl⟩
    refine ⟨_, ht, List.mem_map.2 ⟨h, ?_, rfl⟩⟩
    split_ifs <;> simpa using hh

theorem nodup_ends {D : Diagram ι} {walk : List (ι × Bool)} (h : (walk.map Prod.fst).Nodup) :
    (ends D walk).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b hab => congrArg Prod.snd hab) ?_
    split_ifs
    · exact List.nodup_range
    · exact List.nodup_reverse.2 List.nodup_range
  · refine (List.pairwise_map.1 h).imp fun {x y} hxy z hz hz' => hxy ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨_, -, h'⟩ := List.mem_map.1 hz'
    exact (congrArg Prod.fst h').symm

theorem count_flatten_ofFn {α : Type*} [DecidableEq α] (l : Fin k → List α) (a : α) :
    (List.ofFn l).flatten.count a = ∑ c, (l c).count a := by
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

theorem flatten_ends (D : Diagram ι) (walk : Fin k → List (ι × Bool)) :
    (List.ofFn fun c => ends D (walk c)).flatten = ends D (List.ofFn walk).flatten := by
  have h : (List.ofFn fun c => ends D (walk c)) = (List.ofFn walk).map (ends D) := by
    rw [List.map_ofFn]
    rfl
  rw [h, ← List.flatMap_def, List.flatten_eq_flatMap]
  exact List.flatMap_assoc.symm

/-- The ends of a chord of `D` as a relation: two end points are equal or joined by a chord. -/
theorem joined_congr {D : Diagram ι} {x y : ι × ℕ} (h : x = y ∨ s(x, y) ∈ D.chords) (z : ι × ℕ) :
    (x = z ∨ s(x, z) ∈ D.chords) ↔ (y = z ∨ s(y, z) ∈ D.chords) := by
  rcases h with rfl | h
  · rfl
  · have key : ∀ {x y : ι × ℕ}, s(x, y) ∈ D.chords → ∀ z, x = z ∨ s(x, z) ∈ D.chords →
        y = z ∨ s(y, z) ∈ D.chords := by
      rintro x y h z (rfl | h')
      · exact .inr (Sym2.eq_swap ▸ h)
      · have := D.isValid_chords.eq_of_mem h h' (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)
        exact .inl (Sym2.congr_right.1 this)
    exact ⟨key h z, key (Sym2.eq_swap ▸ h) z⟩

/-- Two end points get the same letter exactly when they are the ends of one chord. -/
theorem findIdx_eq_iff {D : Diagram ι} {L : List (ι × ℕ)} {x y : ι × ℕ} (hx : x ∈ L) :
    (L.findIdx fun z => x = z ∨ s(x, z) ∈ D.chords) =
        (L.findIdx fun z => y = z ∨ s(y, z) ∈ D.chords) ↔ (x = y ∨ s(x, y) ∈ D.chords) := by
  constructor
  · intro h
    have h₁ := List.findIdx_lt_length_of_exists (p := fun z => decide (x = z ∨ s(x, z) ∈ D.chords))
      ⟨x, hx, by simp⟩
    have h₂ := List.findIdx_getElem (w := h₁)
    have h₃ := List.findIdx_getElem (w := h ▸ h₁)
    simp only [← h, decide_eq_true_eq] at h₂ h₃
    refine (joined_congr h₂ y).2 ?_
    rwa [eq_comm, Sym2.eq_swap] at h₃
  · intro h
    congr 1
    funext z
    exact decide_eq_decide.2 (joined_congr h z)

section Walk

variable {walk : Fin k → List (ι × Bool)} (hw : ∀ s, ∑ c, ((walk c).map Prod.fst).count s = 1)

include hw

theorem count_walk (s : ι) : ((List.ofFn walk).flatten.map Prod.fst).count s = 1 := by
  rw [← hw s, ← count_flatten_ofFn, List.map_flatten, List.map_ofFn]
  rfl

theorem nodup_flatten_ends (D : Diagram ι) :
    (List.ofFn fun c => ends D (walk c)).flatten.Nodup := by
  rw [flatten_ends]
  exact nodup_ends (List.nodup_iff_count_le_one.2 fun s => (count_walk hw s).le)

theorem mem_flatten_ends {D : Diagram ι} {x : ι × ℕ} :
    x ∈ (List.ofFn fun c => ends D (walk c)).flatten ↔ x ∈ Raw.points D.chords := by
  rw [flatten_ends, mem_ends, and_iff_left_iff_imp]
  exact fun _ => List.count_pos_iff.1 (by rw [count_walk hw]; exact one_pos)

/-- The words of the circles form a Gauss code. -/
theorem isCode_word (D : Diagram ι) : IsCode (word D walk) := by
  intro c a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  set L := (List.ofFn fun c => ends D (walk c)).flatten with hL
  have hxL : x ∈ L := (mem_flatten_ends hw).2 (mem_ends.1 hx).1
  obtain ⟨e, he, hxe⟩ := Raw.mem_points.1 (mem_ends.1 hx).1
  obtain ⟨y, rfl⟩ := hxe
  have hword : (List.ofFn (word D walk)).flatten =
      L.map fun x => L.findIdx fun y => x = y ∨ s(x, y) ∈ D.chords := by
    rw [hL, List.map_flatten, List.map_ofFn]
    rfl
  rw [← count_flatten_ofFn, hword, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_flatten_ends hw D).filter _)]
  have hxy : x ≠ y := fun h => D.not_isDiag _ he (Sym2.mk_isDiag_iff.2 h)
  rw [← Finset.card_pair hxy]
  congr 1
  ext z
  rw [List.mem_toFinset, List.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Function.comp_apply, beq_iff_eq, eq_comm (b := List.findIdx _ _), findIdx_eq_iff hxL]
  constructor
  · rintro ⟨-, rfl | h⟩
    · exact .inl rfl
    · have := D.isValid_chords.eq_of_mem h he (Sym2.mem_mk_left x z) (Sym2.mem_mk_left x y)
      exact .inr (Sym2.congr_right.1 this)
  · rintro (rfl | rfl)
    · exact ⟨hxL, .inl rfl⟩
    · exact ⟨(mem_flatten_ends hw).2 (Raw.mem_points.2 ⟨_, he, Sym2.mem_mk_right x z⟩), .inr he⟩

end Walk

end Published2.ChordClosure
