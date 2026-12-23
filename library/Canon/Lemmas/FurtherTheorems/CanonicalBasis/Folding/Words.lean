import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Datum
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Places

/-!
# Words of fibres

A word of a Cartan datum gives a word of the unfolded datum: every letter is replaced by its fibre.

* `FurtherTheorems.CanonicalBasis.foldWord`: the word of fibres.
* `FurtherTheorems.CanonicalBasis.place_foldWord_lt_iff`: letters of different places are in the order
  of their places.
-/

namespace QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] [Fintype I] {ν : I → ℕ}

/-- Positions of the right letters, increasing on every vertex, are the places of the variables. -/
theorem place_eq (w : Word ν) (f : Var ν → ℕ) (h1 : ∀ x, w.1[f x]? = some x.1)
    (h2 : ∀ (i : I) (r r' : Fin (ν i)), r < r' → f ⟨i, r⟩ < f ⟨i, r'⟩) (x : Var ν) :
    (place w x : ℕ) = f x := by
  obtain ⟨i, r⟩ := x
  have hp : StrictMono fun r => (place w ⟨i, r⟩ : ℕ) := fun r r' h => place_lt_place w h
  have hf : StrictMono fun r => f ⟨i, r⟩ := h2 i
  refine congrFun ((hp.range_inj hf).1 (Eq.symm ?_)) r
  refine Set.eq_of_subset_of_ncard_le ?_ (le_of_eq ?_) (Set.finite_range _)
  · rintro _ ⟨r, rfl⟩
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 (h1 ⟨i, r⟩)
    obtain ⟨⟨j, r'⟩, hr'⟩ := (place_bijective w).2 ⟨f ⟨i, r⟩, length_word w ▸ hlt⟩
    obtain rfl : j = i := (letter_place w ⟨j, r'⟩).symm.trans (by rw [hr']; exact he)
    exact ⟨r', congrArg Fin.val hr'⟩
  · rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hp.injective,
      Set.ncard_image_of_injective _ hf.injective]

end QuantumGroup.PositivityRoute

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

section List

variable {I : Type*} (C : CartanDatum I)

/-- The word of the fibres of the letters of a word. -/
def foldList (w : List I) : List (FoldVertex C) :=
  w.flatMap fun i => List.ofFn fun s => ⟨i, s⟩

@[simp] theorem foldList_nil : foldList C [] = [] := rfl

@[simp] theorem foldList_cons (i : I) (w : List I) :
    foldList C (i :: w) = (List.ofFn fun s => ⟨i, s⟩) ++ foldList C w := rfl

@[simp] theorem foldList_append (w w' : List I) :
    foldList C (w ++ w') = foldList C w ++ foldList C w' := List.flatMap_append

/-- The place at which the fibre of the letter at a place begins. -/
def foldOffset (w : List I) (p : ℕ) : ℕ := ((w.take p).map C.d).sum

/-- The letters of a word of fibres. -/
theorem getElem?_foldList (w : List I) (p : ℕ) (hp : p < w.length) (s : Fin (C.d w[p])) :
    (foldList C w)[foldOffset C w p + s]? = some ⟨w[p], s⟩ := by
  induction w generalizing p with
  | nil => simp at hp
  | cons i w ih =>
    rw [foldList_cons]
    rcases p with _ | p
    · have hs : (s : ℕ) < (List.ofFn fun s : Fin (C.d i) => (⟨i, s⟩ : FoldVertex C)).length := by
        rw [List.length_ofFn]
        exact s.2
      simp only [foldOffset, List.take_zero, List.map_nil, List.sum_nil, zero_add]
      rw [List.getElem?_append_left hs, List.getElem?_eq_getElem hs, List.getElem_ofFn]
      rfl
    · have h := ih p (by simpa using hp) s
      rw [List.getElem?_append_right (by simp [foldOffset]; omega)]
      simpa [foldOffset, add_assoc] using h

/-- The fibres of later letters begin after the fibres of earlier ones end. -/
theorem foldOffset_add_lt {w : List I} {p q : ℕ} (hp : p < w.length) (h : p < q)
    (s : Fin (C.d w[p])) : foldOffset C w p + s < foldOffset C w q := by
  have h1 : foldOffset C w (p + 1) = foldOffset C w p + C.d w[p] := by
    simp only [foldOffset, List.take_succ_eq_append_getElem hp, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h2 : foldOffset C w (p + 1) ≤ foldOffset C w q :=
    List.Sublist.sum_le_sum (((List.take_prefix_take_left (l := w)
      (show p + 1 ≤ q from h)).sublist).map C.d) fun _ _ => Nat.zero_le _
  omega

end List

variable {I : Type} [LinearOrder I] (C : CartanDatum I)

/-- A vertex occurs in a word of fibres as often as the vertex below in the word. -/
theorem count_foldList (w : List I) (x : FoldVertex C) :
    (foldList C w).count x = w.count x.vertex := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [foldList_cons, List.count_append, ih, List.count_cons, add_comm]
    congr 1
    have hn : (List.ofFn fun s : Fin (C.d i) => (⟨i, s⟩ : FoldVertex C)).Nodup :=
      List.nodup_ofFn.2 fun s t h => by simpa using h
    obtain ⟨j, t⟩ := x
    by_cases h : i = j
    · subst h
      rw [List.count_eq_one_of_mem hn (List.mem_ofFn.2 ⟨t, rfl⟩)]
      simp
    · rw [List.count_eq_zero.2 fun hx => h ?_]
      · simp [h]
      · obtain ⟨s, hs⟩ := List.mem_ofFn.1 hx
        exact congrArg FoldVertex.vertex hs

variable (ν : I → ℕ)

/-- The weight of the words of fibres. -/
abbrev foldWeight : FoldVertex C → ℕ := fun x => ν x.vertex

variable {ν}

/-- The word of fibres of a word. -/
def foldWord (w : Word ν) : Word (foldWeight C ν) :=
  ⟨foldList C w.1, fun x => (count_foldList C w.1 x).trans (w.2 _)⟩

variable [Fintype I]

/-- The letter of a word at the place of a variable. -/
theorem getElem_place (w : Word ν) (x : Var ν) :
    w.1[(place w x : ℕ)]'(lt_of_lt_of_eq (place w x).2 (length_word w).symm) = x.1 :=
  letter_place w x

/-- The fibre of an earlier letter ends before the fibre of a later one begins. -/
theorem foldOffset_place_lt (w : Word ν) {x y : Var ν} (h : place w x < place w y)
    (s : Fin (C.d x.1)) : foldOffset C w.1 (place w x) + s < foldOffset C w.1 (place w y) := by
  have h1 := foldOffset_add_lt C (w := w.1) (p := place w x)
    (lt_of_lt_of_eq (place w x).2 (length_word w).symm) (Fin.lt_def.1 h)
    (Fin.cast (congrArg C.d (getElem_place w x)).symm s)
  exact h1

/-- The places of the variables in a word of fibres. -/
theorem place_foldWord (w : Word ν) (x : FoldVertex C) (r : Fin (ν x.vertex)) :
    (place (foldWord C w) ⟨x, r⟩ : ℕ) =
      foldOffset C w.1 (place w ⟨x.vertex, r⟩) + x.index := by
  refine place_eq (foldWord C w) (fun y : Var (foldWeight C ν) =>
    foldOffset C w.1 (place w ⟨y.1.vertex, y.2⟩) + y.1.index) (fun ⟨⟨i, s⟩, r⟩ => ?_)
    (fun ⟨i, s⟩ r r' h => ?_) ⟨x, r⟩
  · have hp : (place w ⟨i, r⟩ : ℕ) < w.1.length :=
      lt_of_lt_of_eq (place w ⟨i, r⟩).2 (length_word w).symm
    have hi : w.1[(place w ⟨i, r⟩ : ℕ)] = i := getElem_place w ⟨i, r⟩
    have h1 := getElem?_foldList C w.1 _ hp
    rw [hi] at h1
    exact h1 s
  · exact (foldOffset_place_lt C w (x := ⟨i, r⟩) (y := ⟨i, r'⟩) (place_lt_place w h) s).trans_le
      (Nat.le_add_right _ _)

/-- Variables of different letters are placed in a word of fibres in the order of the letters. -/
theorem place_foldWord_lt_iff (w : Word ν) {x y : FoldVertex C} {r : Fin (ν x.vertex)}
    {r' : Fin (ν y.vertex)} (h : (⟨x.vertex, r⟩ : Var ν) ≠ ⟨y.vertex, r'⟩) :
    place (foldWord C w) ⟨x, r⟩ < place (foldWord C w) ⟨y, r'⟩ ↔
      place w ⟨x.vertex, r⟩ < place w ⟨y.vertex, r'⟩ := by
  rw [Fin.lt_def, place_foldWord, place_foldWord]
  rcases lt_trichotomy (place w ⟨x.vertex, r⟩) (place w ⟨y.vertex, r'⟩) with h1 | h1 | h1
  · exact iff_of_true ((foldOffset_place_lt C w h1 x.index).trans_le (Nat.le_add_right _ _)) h1
  · exact absurd ((place_bijective w).1 h1) h
  · exact iff_of_false (((foldOffset_place_lt C w h1 y.index).trans_le
      (Nat.le_add_right _ _)).not_gt) h1.not_gt

end FurtherTheorems.CanonicalBasis
