/-
The webs of words in the generators of the categorified quantum group under a foamation.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.FoamCalculus.Words

/-!
# Ladders of words

The ladder of a letter leads from the erased labels of its weight to those of the weight after
it, or to the zero object when one of the two weights is not bounded, and so does the ladder of
a word.

* `FoamCat.eraseObject_foamObj`: the erased sequence of a weight.
* `FoamCat.wordAct_rungLetter`, `FoamCat.wordAct_rungWord`: where the ladders lead.
* `FoamCat.rungWord_append`: the ladder of a concatenation.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m : ℕ} (n : ℕ)

/-- The object of a weight with its zeros erased. -/
theorem eraseObject_foamObj (k : Type u) [CommRing k] (lam : Fin m → ℤ) :
    eraseObject (underObj (foamObj k n lam)) =
      if IsBounded n lam then some (eraseZeros (labels lam)) else none := by
  simp only [foamObj, underObj, sumsOf, Bicategory.FormalSums.of,
    Bicategory.FormalSums.as]
  by_cases h : IsBounded n lam
  · simp [eraseObject, labels, h, List.map_ofFn, Function.comp_def]
  · simp [eraseObject, h]

/-- The killing vertex leads every object to the zero object. -/
theorem webAct_killStep (o : Option (List ℕ)) : webAct n killStep o = none := by
  rcases o with _ | (_ | ⟨a, l⟩)
  · rfl
  · rfl
  · simp [webAct, killStep, WebStep.apply, WebStep.splitLabels]

/-- The ladder of a word of a concatenation. -/
theorem rungWord_append (v w : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) :
    rungWord n (v ++ w) lam =
      rungWord n v (wordAct (act (glRoot m)) w lam) ++ rungWord n w lam := by
  induction v with
  | nil => rfl
  | cons l v ih => simp [rungWord, ih, wordAct_append]

/-- The ladder of a concatenation, with the weight in between named. -/
theorem rungWord_append_of_eq {v w : List (Letter (Fin (m - 1)))} {lam mu : Fin m → ℤ}
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    rungWord n (v ++ w) lam = rungWord n v mu ++ rungWord n w lam := by
  rw [rungWord_append, hw]

/-- The ladder of a letter leads to the weight after it, or to the zero object when one of the
weights is not bounded. -/
theorem wordAct_rungLetter (l : Letter (Fin (m - 1))) (lam : Fin m → ℤ) :
    wordAct (webAct n) (rungLetter n l lam)
        (if IsBounded n lam then some (eraseZeros (labels lam)) else none) =
      if IsBounded n lam ∧ IsBounded n (act (glRoot m) l lam) then
        some (eraseZeros (labels (act (glRoot m) l lam))) else none := by
  by_cases h : IsBounded n lam ∧ IsBounded n (act (glRoot m) l lam)
  swap
  · rw [rungLetter, if_neg h, if_neg h, wordAct_cons, wordAct_nil, webAct_killStep]
  rw [rungLetter, if_pos h, if_pos h, if_pos h.1]
  obtain ⟨e, i⟩ := l
  have hab : (rightUpright i : ℕ) = leftUpright i + 1 := rfl
  have cut := labels_eq_cut lam hab
  have cut' := labels_eq_cut (act (glRoot m) (e, i) lam) hab
  have off : ∀ a, a ≠ leftUpright i → a ≠ rightUpright i →
      act (glRoot m) (e, i) lam a = lam a := fun a h₁ h₂ => by
    simp only [leftUpright, rightUpright, ne_eq, Fin.ext_iff] at h₁ h₂
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, Fin.ext_iff, h₁, h₂]
  have hL : (labels (act (glRoot m) (e, i) lam)).take (leftUpright i) =
      (labels lam).take (leftUpright i) := by
    apply List.ext_getElem
    · simp [labels]
    · intro j hj _
      simp only [labels, List.length_take, List.length_ofFn, leftUpright] at hj
      simp only [labels, List.getElem_take, List.getElem_ofFn]
      rw [off] <;> simp [leftUpright, rightUpright, Fin.ext_iff] <;> omega
  have hR : (labels (act (glRoot m) (e, i) lam)).drop (rightUpright i + 1) =
      (labels lam).drop (rightUpright i + 1) := by
    apply List.ext_getElem
    · simp [labels]
    · intro j hj _
      simp only [labels, List.length_drop, List.length_ofFn, rightUpright] at hj
      simp only [labels, List.getElem_drop, List.getElem_ofFn]
      rw [off] <;> simp [leftUpright, rightUpright, Fin.ext_iff] <;> omega
  rw [hL, hR] at cut'
  have ha : act (glRoot m) (e, i) lam (leftUpright i) = lam (leftUpright i) + (e : ℤ) := by
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, leftUpright, Fin.ext_iff]
  have hb : act (glRoot m) (e, i) lam (rightUpright i) = lam (rightUpright i) - (e : ℤ) := by
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, rightUpright, Fin.ext_iff,
      sub_eq_add_neg]
  obtain ⟨ha0, han⟩ := h.1 (leftUpright i)
  obtain ⟨hb0, hbn⟩ := h.1 (rightUpright i)
  obtain ⟨ha0', han'⟩ := h.2 (leftUpright i)
  obtain ⟨hb0', hbn'⟩ := h.2 (rightUpright i)
  rw [ha] at cut' ha0' han'
  rw [hb] at cut' hb0' hbn'
  rw [congrArg eraseZeros cut, cut']
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp only [Units.val_one, Units.val_neg] at *
  · rw [if_pos trivial, show (leftUpright i : ℕ) = i from rfl,
      show (rightUpright i : ℕ) + 1 = i + 2 from rfl]
    have h' := wordAct_eRung (n := n) ((labels lam).take i) (lam (leftUpright i)).toNat
      ((lam (rightUpright i)).toNat - 1) 1 ((labels lam).drop (i + 2)) (by omega)
    convert h' using 8 <;> omega
  · rw [if_neg (by decide), show (leftUpright i : ℕ) = i from rfl,
      show (rightUpright i : ℕ) + 1 = i + 2 from rfl]
    have h' := wordAct_fRung (n := n) ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
      (lam (rightUpright i)).toNat 1 ((labels lam).drop (i + 2)) (by omega)
    convert h' using 8 <;> omega

/-- The ladder of a word leads to the weight after it or to the zero object. -/
theorem wordAct_rungWord (w : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) :
    wordAct (webAct n) (rungWord n w lam)
        (if IsBounded n lam then some (eraseZeros (labels lam)) else none) = none ∨
      wordAct (webAct n) (rungWord n w lam)
        (if IsBounded n lam then some (eraseZeros (labels lam)) else none) =
      if IsBounded n (wordAct (act (glRoot m)) w lam) then
        some (eraseZeros (labels (wordAct (act (glRoot m)) w lam))) else none := by
  induction w with
  | nil => exact Or.inr rfl
  | cons l w ih =>
    rw [rungWord, wordAct_append]
    rcases ih with h | h
    · rw [h, wordAct_webAct_none]
      exact Or.inl rfl
    rw [h, wordAct_rungLetter, wordAct_cons]
    split_ifs with h₁ h₂
    · exact Or.inr rfl
    · exact absurd h₁.2 h₂
    · exact Or.inl rfl
    · exact Or.inl rfl

end FoamCat
