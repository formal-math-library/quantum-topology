import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.RestrictedWeight

/-!
# The recursion of the values of a crossing

A word in colours `i : I` of black strands and `m : ℕ` of red strands of weights `L m` has the
weight `∑ L m - ∑ α_i`. Between two words there is a value defined by recursion on the last letter
of the first: a black letter `j` erases each `j` of the second word, weighted by the quantum
integer of the weight to the left of it, and a red letter erases its colour, weighted by the power
of the root of `q` that the letters on its right give.

## Main definitions

* `FloerLinks.Webster.lettersWeight`: the weight of a word.
* `FloerLinks.Webster.crossingValue`: the values.
* `FloerLinks.Webster.groupWord`: the word of groups of black strands behind red strands.
-/

namespace FloerLinks.Webster

open QuantumGroup

universe u v

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} (C : CartanDatum I) (L : ℕ → I → ℤ)

/-- The weight of a letter: minus a simple root or the weight of a red colour. -/
def letterWeight : I ⊕ ℕ → I → ℤ
  | .inl i => fun a => -C.cartan a i
  | .inr m => L m

/-- The weight of a word. -/
def lettersWeight (w : List (I ⊕ ℕ)) : I → ℤ :=
  (w.map (letterWeight C L)).sum

/-- The weight of the empty word is zero. -/
@[simp] theorem lettersWeight_nil : lettersWeight C L [] = 0 := rfl

/-- The weight of a word that begins with a letter. -/
@[simp] theorem lettersWeight_cons (a : I ⊕ ℕ) (w : List (I ⊕ ℕ)) :
    lettersWeight C L (a :: w) = letterWeight C L a + lettersWeight C L w := by
  simp [lettersWeight]

/-- The weight of a juxtaposition. -/
@[simp] theorem lettersWeight_append (v w : List (I ⊕ ℕ)) :
    lettersWeight C L (v ++ w) = lettersWeight C L v + lettersWeight C L w := by
  simp [lettersWeight]

/-- The exponent of a red colour moving past the letters of a word. -/
def redLetterExponent (D : ℤ) (m : ℕ) (w : List (I ⊕ ℕ)) : ℤ :=
  -(w.map fun
    | .inl i => D * (C.d i * L m i)
    | .inr _ => 0).sum

/-- The exponent of a juxtaposition. -/
theorem redLetterExponent_append (D : ℤ) (m : ℕ) (v w : List (I ⊕ ℕ)) :
    redLetterExponent C L D m (v ++ w) =
      redLetterExponent C L D m v + redLetterExponent C L D m w := by
  simp [redLetterExponent]
  ring

variable [DecidableEq I]

/-- The ways to erase a letter `j` from a word, each with the entry at `j` of the weight on its
left, when the weight left of the word is `x`. -/
def lowerTerms (j : I) : (I → ℤ) → List (I ⊕ ℕ) → List (ℤ × List (I ⊕ ℕ))
  | _, [] => []
  | x, a :: w =>
    (if a = .inl j then [(x j, w)] else []) ++
      (lowerTerms j (x + letterWeight C L a) w).map fun t => (t.1, a :: t.2)

/-- Erasing a letter from a juxtaposition erases it on either side. -/
theorem lowerTerms_append (j : I) : ∀ (x : I → ℤ) (v w : List (I ⊕ ℕ)),
    lowerTerms C L j x (v ++ w) =
      (lowerTerms C L j x v).map (fun t => (t.1, t.2 ++ w)) ++
        (lowerTerms C L j (x + lettersWeight C L v) w).map fun t => (t.1, v ++ t.2)
  | x, [], w => by simp [lowerTerms]
  | x, a :: v, w => by
    rw [List.cons_append, lowerTerms, lowerTerms, lowerTerms_append j (x + letterWeight C L a) v w]
    by_cases h : a = .inl j <;> simp [h, List.map_map, Function.comp_def, add_assoc]

/-- A red letter is never erased. -/
theorem lowerTerms_inr (j : I) (x : I → ℤ) (m : ℕ) :
    lowerTerms C L j x [.inr m] = [] := by
  simp [lowerTerms]

variable {k : Type v} [CommRing k] (z : kˣ) (D : ℤ)

/-- The values between two words, the first one listed from its right end. The unit `z` is the
`D`-th root of `q`. -/
def crossingValue : List (I ⊕ ℕ) → List (I ⊕ ℕ) → k
  | [], u => if u = [] then 1 else 0
  | .inl j :: s, u =>
    ((lowerTerms C L j 0 u).map fun t =>
      qBinomialInt ((z ^ D) ^ C.d j) t.1 1 * crossingValue s t.2).sum
  | .inr m :: s, u =>
    if .inr m ∈ u then
      (z ^ redLetterExponent C L D m (u.drop (u.idxOf (.inr m) + 1)) : kˣ) *
        crossingValue s (u.erase (.inr m))
    else 0

/-- A red letter is moved past the letters on its right. -/
theorem crossingValue_inr_cons {m : ℕ} {v w : List (I ⊕ ℕ)} (s : List (I ⊕ ℕ))
    (hv : (.inr m : I ⊕ ℕ) ∉ v) :
    crossingValue C L z D (.inr m :: s) (v ++ .inr m :: w) =
      (z ^ redLetterExponent C L D m w : kˣ) * crossingValue C L z D s (v ++ w) := by
  have h1 : (v ++ .inr m :: w).idxOf (.inr m) = v.length := by
    rw [List.idxOf_append_of_notMem hv, List.idxOf_cons_self, add_zero]
  rw [crossingValue, if_pos (by simp), h1, List.erase_append_right _ hv, List.erase_cons_head]
  simp

/-- The value at a word that begins with a black letter vanishes, as no weight is on its left. -/
theorem crossingValue_inl_cons : ∀ (s : List (I ⊕ ℕ)) (i : I) (u : List (I ⊕ ℕ)),
    crossingValue C L z D s (.inl i :: u) = 0
  | [], i, u => by simp [crossingValue]
  | .inl j :: s, i, u => by
    rw [crossingValue]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [lowerTerms] at ht
    rcases List.mem_append.1 ht with h | h
    · split_ifs at h
      · obtain rfl := List.mem_singleton.1 h
        simp [qBinomialInt]
      · simp at h
    · obtain ⟨t', -, rfl⟩ := List.mem_map.1 h
      rw [crossingValue_inl_cons s i t'.2, mul_zero]
  | .inr m :: s, i, u => by
    rw [crossingValue, List.erase_cons_tail (by simp), crossingValue_inl_cons s i, mul_zero,
      ite_self]

/-- The word of groups of black letters, listed from the right end, each behind its red letter. -/
def groupWord : List ℕ → List (List I) → List (I ⊕ ℕ)
  | [], _ => []
  | m :: ns, B => groupWord ns B.tail ++ .inr m :: (B.headD []).map .inl

omit [DecidableEq I] in
/-- The word with the black letters of the head group. -/
theorem groupWord_cons (m : ℕ) (ns : List ℕ) (w : List I) (B : List (List I)) :
    groupWord (m :: ns) (w :: B) = groupWord ns B ++ .inr m :: w.map .inl :=
  rfl

omit [DecidableEq I] in
/-- The red letters of a word of groups are the colours of the groups. -/
theorem inr_mem_groupWord {m : ℕ} : ∀ {ns : List ℕ} {B : List (List I)},
    (.inr m : I ⊕ ℕ) ∈ groupWord ns B ↔ m ∈ ns
  | [], _ => by simp [groupWord]
  | a :: ns, B => by
    simp [groupWord, inr_mem_groupWord (ns := ns) (B := B.tail), or_comm]

end FloerLinks.Webster
