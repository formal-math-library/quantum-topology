/-
The closing of strands into circles in the proofs and the official closing map.
-/
import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Lemmas.Links2.Proofs.StrandChord.Join
import Canon.Published2.ChordClosure

/-!
# Closing chord diagrams on strands to circles

The proofs close chord diagrams on upward strands by `Canon.FiniteType.FramedChordSpace.glue`: a
list for every circle names the strands it runs through, each upwards or downwards.  The official
closing map `Published2.ClosingPattern.closure` is given by the same lists, and the two maps agree
on the chord diagrams with any number of chords.

## Main statements

* `Published2.Links.CircleGluing.ofFramed_glue`: the two closing maps agree.
-/

open StrandChord ChordDiagram
open Canon.FiniteType (Skeleton FramedChordSpace)
open Canon.FiniteType.Gluing (IsGluing piece glueWord glueClass)
open Published2.ChordClosure (ends word)
open Published2.Links.StrandWords

namespace Published2.Links.CircleGluing

variable {k m n : ℕ}

/-- Two end points of a diagram drawn by words get the same number exactly when they carry the same
letter. -/
theorem joined_iff {w : Fin m → List (Fin n)} (hw : ∀ a, ∑ s, (w s).count a = 2)
    {x y : Fin m × ℕ} {a : Fin n} (hx : (w x.1)[x.2]? = some a) :
    (x = y ∨ s(x, y) ∈ (ofWords w).chords) ↔ (w y.1)[y.2]? = some a := by
  rw [mk_mem_chords_ofWords hw, hx]
  constructor
  · rintro (rfl | ⟨-, b, hb, h⟩)
    · exact hx
    · rw [h, hb]
  · intro h
    by_cases hxy : x = y
    · exact .inl hxy
    · exact .inr ⟨hxy, a, rfl, h⟩

/-- The number of a letter: the place of its first end on a walk through all strands. -/
def number (w : Fin m → List (Fin n)) (L : List (Fin m × ℕ)) (a : Fin n) : ℕ :=
  L.findIdx fun y => (w y.1)[y.2]? = some a

/-- Different letters have different numbers. -/
theorem number_injective {w : Fin m → List (Fin n)} {L : List (Fin m × ℕ)}
    (hL : ∀ a, ∃ y ∈ L, (w y.1)[y.2]? = some a) : Function.Injective (number w L) := by
  intro a b hab
  have h : ∀ a, ∃ h : number w L a < L.length,
      (w (L[number w L a]).1)[(L[number w L a]).2]? = some a := fun a => by
    obtain ⟨y, hy, hya⟩ := hL a
    have h := List.findIdx_lt_length_of_exists
      (p := fun y : Fin m × ℕ => decide ((w y.1)[y.2]? = some a)) ⟨y, hy, by simpa using hya⟩
    exact ⟨h, of_decide_eq_true (List.findIdx_getElem (w := h))⟩
  obtain ⟨h₁, ha⟩ := h a
  obtain ⟨h₂, hb⟩ := h b
  simp only [hab] at ha
  exact Option.some_injective _ (ha.symm.trans hb)

/-- The official word of a circle, by the letters that are met. -/
theorem word_ofWords {w : Fin m → List (Fin n)} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (q : Fin k → List (Fin m × Bool)) (c : Fin k) :
    word (ofWords w) q c = ((q c).flatMap fun x => if x.2 then w x.1 else (w x.1).reverse).map
      (number w (List.ofFn fun c => ends (ofWords w) (q c)).flatten) := by
  rw [word, ends, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  have h : ((List.range ((ofWords w).count x.1)).map (Prod.mk x.1)).map (fun x =>
      (List.ofFn fun c => ends (ofWords w) (q c)).flatten.findIdx fun y =>
        x = y ∨ s(x, y) ∈ (ofWords w).chords) =
      (w x.1).map (number w (List.ofFn fun c => ends (ofWords w) (q c)).flatten) := by
    rw [count_ofWords hw]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, number]
    congr 1
    funext y
    refine decide_eq_decide.2 (joined_iff hw ?_)
    exact List.getElem?_eq_getElem _
  split_ifs
  · exact h
  · rw [List.map_reverse, List.map_reverse, h, List.map_reverse]

variable (R : Type*) [CommRing R]

/-- **Closing strands to circles**: the closing map of the proofs is the official one. -/
theorem ofFramed_glue (P : ClosingPattern (Fin m) k) (hP : IsGluing P.walk)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    Space.ofFramed k n R (FramedChordSpace.glue hP x) = P.closure R (ofFramed R m n x) := by
  refine LinearMap.congr_fun (f := Space.ofFramed k n R ∘ₗ FramedChordSpace.glue hP)
    (g := P.closure R ∘ₗ ofFramed R m n) (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hw := count_strandWord v
  obtain ⟨p, r, h⟩ := exists_isPlacement hP
  have hr : ∀ s, r s = true ↔ ∃ c, (s, false) ∈ P.walk c := fun s => by
    refine ⟨fun hs => ⟨(p s).1, List.mem_of_getElem? (i := (p s).2) (by rw [h s, hs]; rfl)⟩, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    simpa using (h.eq_of_getElem? hP hi).2
  have hs : (ofWords fun s => v.word (.inr s)).glueSign r =
      (-1 : ℤ) ^ ((Raw.points (ofWords fun s => v.word (.inr s)).chords).filter fun x =>
        ∃ c, (x.1, false) ∈ P.walk c).card :=
    congrArg (fun s : Finset (Fin m × ℕ) => (-1 : ℤ) ^ s.card) <|
      Finset.filter_congr fun x _ => hr x.1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedChordSpace.glue_ofDiagram_mk,
    ofFramed_ofDiagram, ClosingPattern.closure_of, ofOther_mk, glueClass, map_zsmul,
    ← glueSign_ofWords h hP hw, hs]
  refine congrArg _ ?_
  have hL : ∀ a, ∃ y ∈ (List.ofFn fun c => ends (ofWords fun s => v.word (.inr s))
      (P.walk c)).flatten, (v.word (.inr y.1))[y.2]? = some a := fun a => by
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw a]; exact two_ne_zero)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hs))
    refine ⟨(s, i), (ChordClosure.mem_flatten_ends P.sum_count).2 ?_, hi⟩
    rw [Diagram.mem_points_iff, count_ofWords hw]
    exact (List.getElem?_eq_some_iff.1 hi).1
  rw [ClosingPattern.close, ← Space.ofWords_of_isCode]
  refine (Space.ofFramed_classOf k n R (Fintype.card_fin n) (fun a => ?_)
    (number_injective (w := fun s => v.word (.inr s)) hL)).trans (congrArg _ (funext fun c => ?_))
  · exact (Canon.FiniteType.Gluing.count_glueWord hP v.word a).trans (v.count_eq_two a)
  · exact (word_ofWords hw P.walk c).symm

end Published2.Links.CircleGluing
