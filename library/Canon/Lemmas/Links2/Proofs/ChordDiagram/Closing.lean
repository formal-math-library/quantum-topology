/-
The two ways to join the strands of chord diagrams into circles agree.
-/
import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.Links2.Proofs.StrandChord.ChordSum
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic
import Canon.Published2.ChordClosure

/-!
# Closing chord diagrams on strands

The proofs on finite type invariants join the strands of a chord diagram into circles, a circle
running through its strands upwards or downwards, with a sign for each end of a chord on a strand
that is run through downwards (`Canon.FiniteType.FramedChordSpace.glue`).  This is the official
closing map `Published2.ClosingPattern.closure`, modulo the four-term relations, for all ways to
join the strands, all numbers of chords and all coefficients.

## Main results

* `Published2.Links.ChordClosure.ofOther_closedWord`: the closed diagrams are the same.
* `Published2.Links.ChordClosure.ofFramed_glue`: the linear maps are the same.
-/

namespace Published2.Links.ChordClosure

open StrandChord Published2.ChordClosure Links.StrandWords
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace)
open Canon.FiniteType.Gluing (IsGluing piece glueWord glueSign count_glueWord)
open _root_.ChordDiagram (OnCircles Space)

variable {m n k : ℕ} (P : ClosingPattern (Fin m) k) (w : ChordWord (Skeleton.strands m) (Fin n))

/-- A function of the places of a word that depends only on the letters. -/
theorem map_range_eq {α β : Type*} {l : List α} {F : ℕ → β} {f : α → β}
    (h : ∀ i (hi : i < l.length), F i = f l[i]) : (List.range l.length).map F = l.map f :=
  List.ext_getElem (by simp) fun i h₁ _ => by simpa using h i (by simpa using h₁)

/-- The words along the circles as a chord word. -/
def closedWord : ChordWord (Skeleton.circles k) (Fin n) :=
  ⟨glueWord P.walk w.word, fun a => (count_glueWord P.sum_count w.word a).trans (w.count_eq_two a)⟩

/-- Two places are joined or equal exactly when they have the same letter. -/
theorem eq_or_mem_chords_iff {s : Fin m} {i : ℕ} (hi : i < (w.word (.inr s)).length)
    (y : Fin m × ℕ) : ((s, i) = y ∨ s((s, i), y) ∈ (ofOther (.mk w)).chords) ↔
      (w.word (.inr y.1))[y.2]? = some (w.word (.inr s))[i] := by
  rw [ofOther_mk, mk_mem_chords_ofWords (count_strandWord w)]
  constructor
  · rintro (rfl | ⟨-, a, ha, hy⟩)
    · exact List.getElem?_eq_getElem hi
    · rw [hy, ← ha]
      exact List.getElem?_eq_getElem hi
  · intro h
    exact or_iff_not_imp_left.2 fun hne => ⟨hne, _, List.getElem?_eq_getElem hi, h⟩

/-- **The closed diagrams agree**: the words along the circles of the proofs are a Gauss code of the
official closed diagram. -/
theorem ofOther_closedWord :
    OnCircles.ofOther (.mk (closedWord P w)) = P.close (ofOther (.mk w)) := by
  let L := (List.ofFn fun c => ends (ofOther (.mk w)) (P.walk c)).flatten
  let f : Fin n → ℕ := fun a => L.findIdx fun y => (w.word (.inr y.1))[y.2]? = some a
  have key : ∀ a, ∃ y, L[f a]? = some y ∧ (w.word (.inr y.1))[y.2]? = some a := fun a => by
    obtain ⟨s, hs⟩ : ∃ s, a ∈ w.word (.inr s) := by
      by_contra! h
      have := count_strandWord w a
      simp [List.count_eq_zero_of_not_mem (h _)] at this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hlt : f (w.word (.inr s))[i] < L.length := List.findIdx_lt_length_of_exists
      ⟨(s, i), (mem_flatten_ends P.sum_count).2 (by
        rwa [Diagram.mem_points_iff, ofOther_mk, count_ofWords (count_strandWord w)]),
        decide_eq_true (List.getElem?_eq_getElem hi)⟩
    exact ⟨_, List.getElem?_eq_getElem hlt, of_decide_eq_true (List.findIdx_getElem (w := hlt))⟩
  refine OnCircles.ofOther_mk_eq _ _ f (fun a b hab => ?_) fun c => ?_
  · obtain ⟨y, hy, ha⟩ := key a
    obtain ⟨z, hz, hb⟩ := key b
    obtain rfl : y = z := Option.some.inj (hy.symm.trans (hab ▸ hz))
    exact Option.some.inj (ha.symm.trans hb)
  · rw [word, ends, List.map_flatMap]
    refine (List.flatMap_congr fun x _ => ?_).trans List.map_flatMap.symm
    have h : (List.range ((ofOther (.mk w)).count x.1)).map (fun i => L.findIdx fun y =>
        (x.1, i) = y ∨ s((x.1, i), y) ∈ (ofOther (.mk w)).chords) = (w.word (.inr x.1)).map f := by
      rw [ofOther_mk, count_ofWords (count_strandWord w), ← ofOther_mk]
      refine map_range_eq fun i hi => ?_
      simp only [eq_or_mem_chords_iff w hi, f]
    rw [piece]
    split_ifs
    · rw [List.map_map]
      exact h
    · rw [List.map_reverse, List.map_reverse, List.map_reverse, List.map_map]
      exact congrArg List.reverse h

/-- The signs agree: each counts the ends of chords on strands that are run through downwards. -/
theorem glueSign_eq : glueSign P.walk w.word =
    (-1) ^ ((Raw.points (ofOther (.mk w)).chords).filter fun x =>
      ∃ c, (x.1, false) ∈ P.walk c).card := by
  obtain ⟨comp, up, hc, -, hu⟩ := exists_comp_up P.sum_count
  let g : Fin m → ℕ := fun s => if up s then 0 else (w.word (.inr s)).length
  have hl : ∀ l : List (Fin m × Bool), (∀ x ∈ l, up x.1 = x.2) →
      (l.map fun x => if x.2 then (1 : ℤ) else (-1) ^ (w.word (.inr x.1)).length).prod =
        (-1) ^ (l.map fun x => g x.1).sum := fun l h => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ih fun y hy => h y (.tail _ hy), List.map_cons,
        List.sum_cons, pow_add, ← h x (.head _)]
      simp only [g]
      split_ifs <;> rfl
  rw [glueSign, Finset.prod_congr rfl fun c _ => hl _ (hu c), Finset.prod_pow_eq_pow_sum,
    Canon.FiniteType.Gluing.IsGluing.sum_pieces P.sum_count,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ => by simp]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (∃ c, (s, false) ∈ P.walk c) ↔ up s = false := by
    refine ⟨fun ⟨c, h⟩ => hu c _ h, fun h => ⟨comp s, ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hc s _).2 rfl)
    rwa [← h, hu _ x hx]
  have h := count_ofWords (count_strandWord w) s
  rw [Diagram.count] at h
  simp only [g, Finset.filter_filter]
  split_ifs with hu
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => ?_)).symm
    obtain ⟨hx, rfl⟩ := hx
    exact Bool.false_ne_true ((hs.1 hx).symm.trans hu)
  · rw [← h, ofOther_mk]
    refine congrArg _ (Finset.filter_congr fun x _ => ⟨fun hx => ⟨?_, hx⟩, And.right⟩)
    rw [hx]
    exact hs.2 (Bool.eq_false_iff.2 hu)

/-- **The closing maps agree**: for every way to join `m` strands into `k` circles, every number of
chords and every commutative ring, the map of the proofs is the official closing map. -/
theorem ofFramed_glue (R : Type*) [CommRing R] {p : Fin k → List (Fin m × Bool)} (hp : IsGluing p)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    Space.ofFramed k n R (FramedChordSpace.glue hp x) =
      ClosingPattern.closure ⟨p, hp⟩ R (StrandWords.ofFramed R m n x) := by
  refine LinearMap.congr_fun (f := Space.ofFramed k n R ∘ₗ FramedChordSpace.glue hp)
    (g := ClosingPattern.closure ⟨p, hp⟩ R ∘ₗ StrandWords.ofFramed R m n)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedChordSpace.glue_ofDiagram_mk,
    Canon.FiniteType.Gluing.glueClass, map_zsmul,
    show glueWord p w.word = (closedWord ⟨p, hp⟩ w).word from rfl, ChordWord.classOf_word_fin,
    Space.ofFramed_ofDiagram, ofOther_closedWord, StrandWords.ofFramed_ofDiagram,
    ClosingPattern.closure_of, ← glueSign_eq]

end Published2.Links.ChordClosure
