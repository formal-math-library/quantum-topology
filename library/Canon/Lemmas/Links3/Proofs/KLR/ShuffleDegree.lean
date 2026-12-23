import Canon.Lemmas.QuantumGroup.Positivity.Operators.SplitsSum
import Canon.Published3.KLR.Shuffle

/-!
# Choices of parts and shuffles

The terms of the comultiplication of a word are the choices of a part for each of its letters. They
are the shuffles of the two words of letters, and the power of `q` of a term is the degree of the
shuffle.

## Main results

* `Published3.Links.ShuffleDegree.shuffleEquiv`: the shuffles of two words are the choices of parts
  with these words of letters.
* `Published3.Links.ShuffleDegree.splitDegree_eq`
-/

open QuantumGroup QuantumGroup.PositivityRoute KLRAlgebra

namespace Published3.Links.ShuffleDegree

variable {I : Type*} {ν ν' : Multiset I} {i : Seq ν} {j : Seq ν'}

/-- The letters of a part are those at its places. -/
theorem selectLetters_eq {m : ℕ} (f : Fin m → I) (b : Fin m → Bool) (x : Bool) :
    selectLetters f b x = ((Finset.univ.filter fun a => b a = x).sort (· ≤ ·)).map f := by
  refine congrArg (List.map f) (List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    ((List.pairwise_le_finRange m).filter _) (Finset.pairwise_sort _ _) (Multiset.coe_eq_coe.1 ?_))
  rw [Finset.sort_eq]
  rfl

/-- The letters of the two parts are all letters. -/
theorem selectLetters_add {m : ℕ} (f : Fin m → I) (b : Fin m → Bool) :
    (selectLetters f b false + selectLetters f b true : Multiset I) =
      (Finset.univ : Finset (Fin m)).val.map f := by
  rw [selectLetters_eq, selectLetters_eq, ← Multiset.map_coe, ← Multiset.map_coe, Finset.sort_eq,
    Finset.sort_eq, ← Multiset.map_add]
  refine congrArg (Multiset.map f) ?_
  have h : (Finset.univ.filter fun a => b a = true) = Finset.univ.filter fun a => ¬b a = false := by
    simp
  rw [h, Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]

/-- A shuffle is determined by its word and its places. -/
theorem shuffle_ext {s t : KLR.Shuffle i j} (h : s.seq = t.seq) (h' : s.positions = t.positions) :
    s = t := by
  cases s
  cases t
  cases h
  cases h'
  rfl

/-- The words with a choice of a part for each letter such that the letters of the two parts form
two given words. -/
abbrev Choices (i : Seq ν) (j : Seq ν') : Type _ :=
  {p : (Fin (Multiset.card (ν + ν')) → I) × (Fin (Multiset.card (ν + ν')) → Bool) //
    selectLetters p.1 p.2 false = List.ofFn i ∧ selectLetters p.1 p.2 true = List.ofFn j}

/-- The shuffles of two words are the choices of parts whose letters form the two words: the places
of the first word are those of the part `false`. -/
def shuffleEquiv (i : Seq ν) (j : Seq ν') : KLR.Shuffle i j ≃ Choices i j where
  toFun s := ⟨(s.seq, fun a => decide (a ∉ s.positions)), by
    refine ⟨?_, ?_⟩
    · rw [selectLetters_eq, ← s.map_positions]
      simp
    · rw [selectLetters_eq, ← s.map_compl]
      congr 2
      ext a
      simp⟩
  invFun p :=
    { seq := ⟨p.1.1, by
        rw [← selectLetters_add p.1.1 p.1.2, p.2.1, p.2.2, ← Fin.univ_val_map, ← Fin.univ_val_map,
          i.2, j.2]⟩
      positions := Finset.univ.filter fun a => p.1.2 a = false
      map_positions := (selectLetters_eq _ _ _).symm.trans p.2.1
      map_compl := by
        refine Eq.trans ?_ ((selectLetters_eq _ _ _).symm.trans p.2.2)
        refine congrArg (fun S => (Finset.sort S (· ≤ ·)).map p.1.1) ?_
        ext a
        simp }
  left_inv s := shuffle_ext rfl (by ext a; simp)
  right_inv p := Subtype.ext (Prod.ext rfl (funext fun a => by simp))

/-- **The power of `q`** of a choice of parts is the degree of the shuffle. -/
theorem splitDegree_eq (C : CartanDatum I) (p : Choices i j) :
    splitDegree C p.1.1 p.1.2 = ((shuffleEquiv i j).symm p).degree C.pairing := by
  have h : ((shuffleEquiv i j).symm p).positions = Finset.univ.filter fun a => p.1.2 a = false :=
    rfl
  rw [splitDegree, KLR.Shuffle.degree, Finset.sum_neg_distrib, Finset.sum_filter,
    Finset.sum_product, h, Finset.compl_filter, Finset.sum_filter]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_filter]
  cases hx : p.1.2 x
  · simp
  · refine (Finset.sum_congr rfl fun y _ => ?_).trans (if_pos (by simp)).symm
    rw [if_congr (and_congr_right_iff.2 fun _ => and_iff_right rfl) rfl rfl]
    by_cases hy : p.1.2 y = false
    · simp only [hy, and_true, if_true]
      rfl
    · simp [hy]

end Published3.Links.ShuffleDegree
