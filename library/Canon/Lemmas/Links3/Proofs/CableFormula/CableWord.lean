/-
The cable of a braid word in the proof of the cabling formula and in the library.
-/
import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Links3.Proofs.CableFormula.BraidAction

/-!
# Cables of braid words

`Canon.CableFormula.cableLetters` and `KnotsQuivers.cableWord` replace every letter of a braid word
by a grid of letters in which two blocks of parallel strands cross.  For an inverse letter the two
lists of letters are equal; for a generator one list is the reverse of the other, and the two words
are the same braid, because their letters differ by exchanges of letters that are far apart.

## Main results

* `Published3.Links.CableWord.toWord_cableLetters_inverse`: equal lists for an inverse letter.
* `Published3.Links.CableWord.toWord_cableLetters_generator`: reversed lists for a generator.
* `Published3.Links.CableWord.mk_cableLetters`: the same braid for every word.
-/

noncomputable section

namespace Published3.Links.CableWord

open Canon.CableFormula BraidAction

/-- The grid in the order of its two coordinates. -/
theorem gridLetters_eq : ∀ a b : ℕ, gridLetters a b =
    (List.range a).reverse.flatMap fun i => (List.range b).map (i + ·)
  | 0, b => rfl
  | a + 1, b => by
    rw [gridLetters, gridLetters_eq a b, List.range_succ_eq_map, List.reverse_cons,
      List.flatMap_append, List.map_flatMap, ← List.map_reverse, List.flatMap_map]
    congr 1
    · refine List.flatMap_congr fun i _ => ?_
      rw [List.map_map]
      exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega
    · simp [rowLetters]

/-- The grid read backwards. -/
theorem reverse_gridLetters (a b : ℕ) : (gridLetters a b).reverse =
    (List.range a).flatMap fun i => (List.range b).reverse.map (i + ·) := by
  rw [gridLetters_eq, List.reverse_flatMap, List.reverse_reverse]
  exact List.flatMap_congr fun i _ => (List.map_reverse ..).symm

/-- A product of pairs can be taken one entry after the other when each second entry commutes with
the later first entries. -/
theorem prod_map_mul_of_commute {G : Type*} [Monoid G] (u v : ℕ → G)
    (h : ∀ i j, i < j → Commute (u i) (v j)) (a : ℕ) :
    ((List.range a).map fun i => v i * u i).prod =
      ((List.range a).map v).prod * ((List.range a).map u).prod := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hc : Commute ((List.range a).map u).prod (v a) := by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact h i a (List.mem_range.1 hi)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih]
    rw [mul_assoc, ← mul_assoc _ (v a), hc.eq, mul_assoc, mul_assoc]

/-- A grid of elements, far ones of which commute, has the same product along its rows as along
its columns. -/
theorem prod_gridLetters {G : Type*} [Monoid G] : ∀ (b a : ℕ) (s : ℕ → G),
    (∀ i j, i + 2 ≤ j → Commute (s i) (s j)) →
      ((List.range a).map fun i => ((List.range b).reverse.map fun j => s (i + j)).prod).prod =
        ((gridLetters b a).map s).prod
  | 0, a, s, hs => by simp [gridLetters]
  | b + 1, a, s, hs => by
    have ih := prod_gridLetters b a (fun i => s (1 + i)) fun i j h => hs _ _ (by omega)
    have h1 : ∀ i, ((List.range (b + 1)).reverse.map fun j => s (i + j)).prod =
        ((List.range b).reverse.map fun j => s (1 + (i + j))).prod * s i := fun i => by
      rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append,
        ← List.map_reverse, List.map_map, List.map_singleton, List.prod_singleton, add_zero]
      congr 2
      exact List.map_congr_left fun j _ => congrArg s (by
        change i + (j + 1) = 1 + (i + j); omega)
    simp only [h1]
    rw [prod_map_mul_of_commute s _ fun i j hij => ?_, ih, gridLetters, List.map_append,
      List.prod_append, List.map_map]
    · rfl
    · refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact hs _ _ (by omega)

variable {n : ℕ} (q : ℕ)

/-- The cable of a generator by the numbers of its letters is the grid read backwards. -/
theorem natLetters_cableLetter (i : Fin (n - 1)) :
    natLetters (n := n * q) (KnotsQuivers.cableLetter q n i) =
      (gridLetters q q).reverse.map fun g => (q * (i : ℕ) + g, true) := by
  rw [reverse_gridLetters, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap,
    natLetters, KnotsQuivers.cableLetter, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [← List.map_reverse, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => Prod.ext ?_ rfl
  simp only [Function.comp_apply, Prod.map_fst]
  rw [Nat.mul_comm, Nat.add_assoc]

/-- The cable of one letter in the proof is its grid. -/
theorem cableLetters_singleton (a : ℕ × Bool) :
    cableLetters q [a] = (gridLetters q q).map fun g => (q * a.1 + g, a.2) := by
  simp [cableLetters, Function.comp_def]

/-- **An inverse letter.** The two lists of letters of its cable are equal. -/
theorem toWord_cableLetters_inverse (i : Fin (n - 1)) :
    toWord (n * q) (cableLetters q [((i : ℕ), false)]) = KnotsQuivers.cableWord q [(i, false)] := by
  have h : natLetters (n := n * q) (KnotsQuivers.cableWord q [(i, false)]) =
      cableLetters q [((i : ℕ), false)] := by
    have h1 := congrArg (fun l : List (ℕ × Bool) => l.reverse.map fun y => (y.1, false))
      (natLetters_cableLetter q i)
    simp only [natLetters, List.map_reverse, List.reverse_reverse, List.map_map] at h1
    rw [cableLetters_singleton]
    simp only [KnotsQuivers.cableWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Bool.false_eq_true, if_false, natLetters, List.map_map, List.map_reverse]
    exact h1
  rw [← h, toWord_natLetters]

/-- **A generator.** The two lists of letters of its cable are reverse to each other. -/
theorem toWord_cableLetters_generator (i : Fin (n - 1)) :
    toWord (n * q) (cableLetters q [((i : ℕ), true)]) =
      (KnotsQuivers.cableWord q [(i, true)]).reverse := by
  have h : natLetters (n := n * q) (KnotsQuivers.cableWord q [(i, true)]).reverse =
      cableLetters q [((i : ℕ), true)] := by
    have h1 := congrArg List.reverse (natLetters_cableLetter q i)
    rw [cableLetters_singleton]
    simp only [KnotsQuivers.cableWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      if_true]
    simp only [natLetters, ← List.map_reverse, List.reverse_reverse] at h1 ⊢
    exact h1
  rw [← h, toWord_natLetters]

/-- The braid of a list of numbered generators is the product of the Artin generators, the letters
that are out of range being left out. -/
theorem mk_toWord_map (N o : ℕ) (l : List ℕ) :
    Braid.BraidGroup.mk N (FreeGroup.mk (toWord N (l.map fun g => (o + g, true)))) =
      (l.map fun g => if h : o + g < N - 1 then
        Braid.BraidGroup.σ (n := N) ⟨o + g, h⟩ else 1).prod := by
  induction l with
  | nil => exact map_one _
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ← ih]
    by_cases h : o + g < N - 1
    · rw [dif_pos h, ← Braid.BraidGroup.mk_of, ← map_mul]
      congr 1
      rw [toWord, List.filterMap_cons, dif_pos h]
      exact (FreeGroup.mul_mk (L₁ := [((⟨o + g, h⟩ : Fin (N - 1)), true)])).symm
    · rw [dif_neg h, one_mul, toWord, List.filterMap_cons, dif_neg h]
      rfl

/-- The two cables of a generator are one braid. -/
theorem mk_cableLetters_generator (i : Fin (n - 1)) :
    Braid.BraidGroup.mk (n * q)
        (FreeGroup.mk (toWord (n * q) (cableLetters q [((i : ℕ), true)]))) =
      Braid.BraidGroup.mk (n * q) (FreeGroup.mk (KnotsQuivers.cableWord q [(i, true)])) := by
  have h1 : KnotsQuivers.cableWord q [(i, true)] = toWord (n * q)
      ((gridLetters q q).reverse.map fun g => (q * (i : ℕ) + g, true)) := by
    rw [← natLetters_cableLetter, toWord_natLetters]
    simp [KnotsQuivers.cableWord]
  rw [h1, cableLetters_singleton, mk_toWord_map, mk_toWord_map, reverse_gridLetters,
    ← prod_gridLetters, List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map]
  · simp only [List.map_map, Function.comp_def]
  · intro j k hjk
    split_ifs with hj hk
    · exact Braid.BraidGroup.σ_comm (by simp only; omega)
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _

/-- **Cables of braid words.** The two cables of a word are the same braid. -/
theorem mk_cableLetters (w : Canon.BraidWord n) :
    Braid.BraidGroup.mk (n * q) (FreeGroup.mk (toWord (n * q) (cableLetters q (natLetters w)))) =
      Braid.BraidGroup.mk (n * q) (FreeGroup.mk (KnotsQuivers.cableWord q w)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 : toWord (n * q) (cableLetters q (natLetters (a :: w : Canon.BraidWord n))) =
        (toWord (n * q) (cableLetters q [((a.1 : ℕ), a.2)]) ++
          toWord (n * q) (cableLetters q (natLetters w)) : List _) := by
      rw [toWord, toWord, toWord, ← List.filterMap_append]
      simp [cableLetters, natLetters]
    have h2 : KnotsQuivers.cableWord q (a :: w) =
        KnotsQuivers.cableWord q [a] ++ KnotsQuivers.cableWord q w := by
      simp [KnotsQuivers.cableWord]
    rw [h1, h2, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, ih]
    obtain ⟨i, _ | _⟩ := a
    · rw [toWord_cableLetters_inverse]
    · rw [mk_cableLetters_generator]

end Published3.Links.CableWord

end
