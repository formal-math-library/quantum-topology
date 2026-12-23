/-
Isomorphic words of letters on sequences of labels.
-/
import Canon.Lemmas.FoamCategories.Invariance.Passages
import Canon.Lemmas.FoamCategories.Invariance.WordsIso

/-!
# Words on labels up to isomorphism

The relation `FoamCat.WordsIso` for words of letters at numbered nodes that act on a sequence of
labels.  Transpositions of a label `0` or `n` with a neighbour cancel with their opposites, and a
rung slides through the passage of such a label.

## Main results

* `FoamCat.LabelsIso`: the relation; `FoamCat.LabelsIso.congr`: it is a congruence.
* `FoamCat.labelsIso_distant`, `FoamCat.labelsIso_transpose`: commutation and cancellation.
* `FoamCat.labelsIso_slide`: a rung slides past two transpositions.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

/-- The weight of `gl_m` with the coordinates `l`. -/
abbrev labelsWeight (m : ℕ) (l : List ℕ) : Fin m → ℤ := fun i => ((l.getD i 0 : ℕ) : ℤ)

variable (k : Type u) [Field k] (n m : ℕ)

/-- Two words of letters are isomorphic at the labels `l` without the weights that are not
`n`-bounded. -/
def LabelsIso (l : List ℕ) (w w' : List (ℤˣ × ℕ × ℕ)) : Prop :=
  WordsIso k n (labelsWeight m l) (nodeWord m w) (nodeWord m w')

variable {k n m} {l l₁ : List ℕ} {u v w w' w'' : List (ℤˣ × ℕ × ℕ)}

namespace LabelsIso

/-- A word is isomorphic to itself. -/
theorem refl (l : List ℕ) (w : List (ℤˣ × ℕ × ℕ)) : LabelsIso k n m l w w := WordsIso.refl _ _

/-- The relation is symmetric. -/
theorem symm (h : LabelsIso k n m l w w') : LabelsIso k n m l w' w := WordsIso.symm h

/-- The relation is transitive. -/
theorem trans (h : LabelsIso k n m l w w') (h' : LabelsIso k n m l w' w'') :
    LabelsIso k n m l w w'' := WordsIso.trans h h'

/-- **Congruence.**  Isomorphic words may be exchanged inside a word. -/
theorem congr (hl : l.length = m) (hv : wordLabels n v l = some l₁)
    (h : LabelsIso k n m l₁ w w') : LabelsIso k n m l (u ++ (w ++ v)) (u ++ (w' ++ v)) := by
  unfold LabelsIso
  rw [nodeWord_append, nodeWord_append, nodeWord_append, nodeWord_append]
  exact WordsIso.congr (weight_of_wordLabels hl hv).1.symm h

end LabelsIso

/-- Letters at distant nodes commute. -/
theorem labelsIso_distant (l : List ℕ) (W V : List (ℤˣ × ℕ × ℕ))
    (h : ∀ s ∈ W, ∀ t ∈ V, s.2.1 + 2 ≤ t.2.1 ∨ t.2.1 + 2 ≤ s.2.1) :
    LabelsIso k n m l (V ++ W) (W ++ V) := by
  have mem : ∀ (w : List (ℤˣ × ℕ × ℕ)) s, s ∈ nodeWord m w → ∃ s' ∈ w, (s.2.1 : ℕ) = s'.2.1 := by
    intro w s hs
    obtain ⟨s', hs', e⟩ := List.mem_filterMap.1 hs
    refine ⟨s', hs', ?_⟩
    split at e
    · cases e
      rfl
    · simp at e
  unfold LabelsIso
  rw [nodeWord_append, nodeWord_append]
  refine wordsIso_distant _ _ _ fun s hs t ht => ?_
  obtain ⟨s', hs', es⟩ := mem W s hs
  obtain ⟨t', ht', et⟩ := mem V t ht
  rw [es, et]
  exact h s' hs' t' ht'

/-- A letter of exponent zero may be left out. -/
theorem labelsIso_zero (l : List ℕ) (e : ℤˣ) (i : ℕ) : LabelsIso k n m l [(e, i, 0)] [] := by
  by_cases hi : i < m - 1
  · unfold LabelsIso
    rw [nodeWord_cons e hi]
    exact wordsIso_zero _ e _
  · simp only [LabelsIso, nodeWord, List.filterMap_cons, dif_neg hi]
    exact WordsIso.refl _ _

/-- The first coordinate at a position. -/
theorem labelsWeight_append (A : List ℕ) (a : ℕ) (B : List ℕ) (h : A.length < m) :
    labelsWeight m (A ++ a :: B) ⟨A.length, h⟩ = a := by
  simp [List.getD_eq_getElem?_getD]

/-- The second coordinate at a position. -/
theorem labelsWeight_append_succ (A : List ℕ) (a b : ℕ) (B : List ℕ) (h : A.length + 1 < m) :
    labelsWeight m (A ++ a :: b :: B) ⟨A.length + 1, h⟩ = b := by
  simp [List.getD_eq_getElem?_getD]

/-- The third coordinate at a position. -/
theorem labelsWeight_append_add_two (A : List ℕ) (a b c : ℕ) (B : List ℕ)
    (h : A.length + 2 < m) :
    labelsWeight m (A ++ a :: b :: c :: B) ⟨A.length + 2, h⟩ = c := by
  simp [List.getD_eq_getElem?_getD]

/-- **A transposition of a label `0` or `n` cancels with its opposite.** -/
theorem labelsIso_transpose (A B : List ℕ) (c d : ℕ) (hl : (A ++ c :: d :: B).length = m)
    (hd : d ≤ n) (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n) :
    LabelsIso k n m (A ++ c :: d :: B)
      [transposeLetter A.length d c, transposeLetter A.length c d] [] := by
  simp at hl
  have hi : A.length < m - 1 := by omega
  unfold LabelsIso
  refine wordsIso_nil_of_multiplicity _ ?_ fun h0 => ?_
  · rcases lt_trichotomy c d with h | rfl | h
    · simp [transposeLetter, h.le, h.not_ge, nodeWord, Udot.wtDiv, hi]
      ring
    · simp [transposeLetter, nodeWord, Udot.wtDiv, hi]
    · simp [transposeLetter, h.le, h.not_ge, nodeWord, Udot.wtDiv, hi]
      ring
  · exact HasFactorialMultiplicity.insertTranspose h0 [] [] hi hd hext
      (by simp [nodeWord, plainWord, wordAct_nil, List.getD_eq_getElem?_getD])
      (by simp [nodeWord, plainWord, wordAct_nil, List.getD_eq_getElem?_getD])
      (hasFactorialMultiplicity_nil n _)

/-- The letter that exchanges a label with a label `0` on its right. -/
theorem labelsIso_transpose_zero (l : List ℕ) (i c : ℕ) :
    LabelsIso k n m l [transposeLetter i c 0] [(-1, i, c)] := by
  simpa [transposeLetter] using LabelsIso.refl l [((-1 : ℤˣ), i, c)]

/-- The letter that exchanges a label with a label `n` on its right. -/
theorem labelsIso_transpose_top (l : List ℕ) (i : ℕ) {c : ℕ} (hc : c ≤ n) :
    LabelsIso k n m l [transposeLetter i c n] [(1, i, n - c)] := by
  rcases hc.lt_or_eq with h | rfl
  · simpa [transposeLetter, h.not_ge] using LabelsIso.refl l [((1 : ℤˣ), i, n - c)]
  · simpa [transposeLetter] using
      (labelsIso_zero (k := k) (n := c) (m := m) l (-1) i).trans (labelsIso_zero l 1 i).symm

/-- Two transpositions with a label `0` or `n` as letters of one sign. -/
theorem labelsIso_leftwardWord_pair (e : ℤˣ) {z : ℕ} (hz : e = 1 ∧ z = 0 ∨ e = -1 ∧ z = n)
    (l : List ℕ) (hl : l.length = m) (A B : List ℕ) (a b x y : ℕ) (hlA : l = A ++ a :: b :: z :: B)
    (ha : (a : ℤ) = z + e * x) (hb : (b : ℤ) = z + e * y) (han : a ≤ n) (hbn : b ≤ n) :
    LabelsIso k n m l (leftwardWord z A.length [a, b])
      [(-e, A.length, x), (-e, A.length + 1, y)] := by
  subst hlA
  have hS : leftwardWord z A.length [a, b] =
      [transposeLetter A.length a z] ++ ([transposeLetter (A.length + 1) b z] ++ []) := by
    simp [leftwardWord, List.mapIdx_cons]
  have hzn : z ≤ n := by omega
  have h₁ : wordLabels n [transposeLetter (A.length + 1) b z] (A ++ a :: b :: z :: B) =
      some (A ++ a :: z :: b :: B) := by
    have := rungLabels_transposeLetter (n := n) (A ++ [a]) B b z hbn hzn
    simpa [wordLabels_cons] using this
  have key : ∀ (i c d : ℕ) (l' : List ℕ), (c : ℤ) = z + e * d → c ≤ n →
      LabelsIso k n m l' [transposeLetter i c z] [(-e, i, d)] := by
    intro i c d l' hc hcn
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : c = d := by simpa using hc
      exact labelsIso_transpose_zero l' i c
    · obtain rfl : d = z - c := by simp at hc; omega
      simpa using labelsIso_transpose_top (k := k) (m := m) l' i hcn
  rw [hS]
  exact (LabelsIso.congr (u := []) hl h₁ (key _ a x _ ha han)).trans
    (LabelsIso.congr (u := [(-e, A.length, x)]) (v := []) hl rfl (key _ b y _ hb hbn))

/-- **A rung slides past two transpositions.**  With `z` one of `0`, `n`, the rung after the
passage of `z` past two labels is the passage after the rung. -/
theorem labelsIso_slide (σ : ℤˣ) (r : ℕ) (A B : List ℕ) {a b a' b' z : ℕ}
    (hz : z = 0 ∨ z = n) (hl : (A ++ a :: b :: z :: B).length = m) (han : a ≤ n) (hbn : b ≤ n)
    (han' : a' ≤ n) (hbn' : b' ≤ n) (ha : (a' : ℤ) = a + σ * r) (hb : (b' : ℤ) = b - σ * r) :
    LabelsIso k n m (A ++ a :: b :: z :: B)
      ((σ, A.length + 1, r) :: leftwardWord z A.length [a, b])
      (leftwardWord z A.length [a', b'] ++ [(σ, A.length, r)]) := by
  have hm : A.length + 2 < m := by simp at hl; omega
  set l := A ++ a :: b :: z :: B with hldef
  have hp : A.length < m - 1 := by omega
  have hq : A.length + 1 < m - 1 := by omega
  set p : Fin (m - 1) := ⟨A.length, hp⟩
  set q : Fin (m - 1) := ⟨A.length + 1, hq⟩
  have e₀ : labelsWeight m l ⟨p, by omega⟩ = a := labelsWeight_append A a _ (by omega)
  have e₁ : labelsWeight m l ⟨q, by omega⟩ = b := labelsWeight_append_succ A a b _ (by omega)
  have e₂ : labelsWeight m l ⟨(q : ℕ) + 1, by omega⟩ = z :=
    labelsWeight_append_add_two A a b z B hm
  have hR : wordLabels n [(σ, A.length, r)] l = some (A ++ a' :: b' :: z :: B) := by
    rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at ha hb
    · rw [rungLabels_E A (z :: B) a b r (by omega) (by omega)]
      congr <;> omega
    · rw [rungLabels_F A (z :: B) a b r (by omega) (by omega)]
      congr <;> omega
  have hl' : (A ++ a' :: b' :: z :: B).length = m := by simpa [hldef] using hl
  -- the sign of the label and the distances
  obtain ⟨e, he, x, y, x', y', hx, hy, hx', hy'⟩ : ∃ e : ℤˣ, (e = 1 ∧ z = 0 ∨ e = -1 ∧ z = n) ∧
      ∃ x y x' y' : ℕ, (a : ℤ) = z + e * x ∧ (b : ℤ) = z + e * y ∧ (a' : ℤ) = z + e * x' ∧
        (b' : ℤ) = z + e * y' := by
    rcases hz with rfl | rfl
    · exact ⟨1, .inl ⟨rfl, rfl⟩, a, b, a', b', by simp, by simp, by simp, by simp⟩
    · refine ⟨-1, .inr ⟨rfl, rfl⟩, z - a, z - b, z - a', z - b', ?_, ?_, ?_, ?_⟩ <;>
        (simp; omega)
  have hz' : (z : ℤ) - e < 0 ∨ (n : ℤ) < (z : ℤ) - e := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have left := LabelsIso.congr (u := [(σ, A.length + 1, r)]) (v := []) hl (wordLabels_nil l)
    (labelsIso_leftwardWord_pair (k := k) e he l hl A B a b x y hldef hx hy han hbn)
  have right := LabelsIso.congr (u := []) hl hR
    (labelsIso_leftwardWord_pair (k := k) e he _ hl' A B a' b' x' y' rfl hx' hy' han' hbn')
  simp only [List.nil_append, List.append_nil, List.cons_append] at left right
  refine left.trans (LabelsIso.trans ?_ right.symm)
  show WordsIso k n (labelsWeight m l) _ _
  simp only [nodeWord_cons _ hq, nodeWord_cons _ hp, show nodeWord m [] = [] from rfl]
  change WordsIso k n (labelsWeight m l) [(σ, q, r), (-e, p, x), (-e, q, y)]
    [(-e, p, x'), (-e, q, y'), (σ, p, r)]
  have hee : (e : ℤ) * e = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  rcases eq_or_ne σ e with rfl | hσ
  · obtain rfl : x' = x + r := by
      have h₁ : (x' : ℤ) = x + r := by
        linear_combination ((σ : ℤ)) * (ha + hx - hx') + ((x' : ℤ) - x - r) * hee.symm
      exact_mod_cast h₁
    obtain rfl : y = y' + r := by
      have h₁ : (y : ℤ) = y' + r := by
        linear_combination ((σ : ℤ)) * (hy' - hy - hb) + ((y : ℤ) - y' - r) * hee.symm
      exact_mod_cast h₁
    exact wordsIso_slide_same σ rfl hz' x y' r (e₀.trans hx) (e₁.trans hy) e₂
  · obtain rfl : σ = -e := Int.units_ne_iff_eq_neg.1 hσ
    obtain rfl : x = x' + r := by
      have h₁ : (x : ℤ) = x' + r := by
        rw [Units.val_neg] at ha
        linear_combination ((e : ℤ)) * (hx' - hx - ha) + ((x : ℤ) - x' - r) * hee.symm
      exact_mod_cast h₁
    obtain rfl : y' = y + r := by
      have h₁ : (y' : ℤ) = y + r := by
        rw [Units.val_neg] at hb
        linear_combination ((e : ℤ)) * (hb + hy - hy') + ((y' : ℤ) - y - r) * hee.symm
      exact_mod_cast h₁
    exact wordsIso_slide_opp e rfl hz' x' y r (e₀.trans hx) (e₁.trans hy) e₂

end FoamCat

end
