/-
The words with one letter in counts of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestParts
import Mathlib.Algebra.DualNumber

/-!
# Linear parts of counts

A function of the chords gives a ring map of the algebra of words to the dual numbers, which reads
the words with one letter.  Such maps are carried along by the differentials and by the maps of
cobordisms.

## Main definitions

* `KnotContact.linearWords φ`: the words with one letter, by the function `φ`.

## Main results

* `KnotContact.DiscCount.evalWords_wordHom_value`, `KnotContact.DiscCount.evalWords_wordDer_value`:
  values of maps and derivations, read off those on the letters.
* `KnotContact.DiscKind.Count.HasLeadingDisc.eq_zero_of_linearWords`: the linear part of a leading
  disc.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

section Eval

variable {X Y E : Type} [Ring E] (f : Y → E)

/-- The value of a word. -/
theorem evalWords_alternatingWord {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin m → Y) :
    evalWords 1 f (MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord β b)) =
      (List.ofFn fun i => f (b i)).prod := by
  have h (γ) := evalWords_inl (1 : Multiplicative (ℤ × ℤ) →* E) f γ
  have h' (x) := evalWords_chordLetter (1 : Multiplicative (ℤ × ℤ) →* E) f x
  simp only [chordLetter] at h'
  simp only [alternatingWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, h, h',
    MonoidHom.one_apply, one_mul, mul_one]

/-- The value of classes with elements between them. -/
theorem evalWords_substMap {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
    (v : Fin m → WordAlgebra ℤ[T;T⁻¹] Y) :
    evalWords 1 f (substMap β v) = (List.ofFn fun i => evalWords 1 f (v i)).prod := by
  have h (γ) := evalWords_inl (1 : Multiplicative (ℤ × ℤ) →* E) f γ
  simp only [substMap_apply, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, h,
    MonoidHom.one_apply, one_mul, mul_one]

variable {f}

/-- The values of a count, read off the letters. -/
theorem DiscCount.evalWords_value (C : DiscCount ℤ[T;T⁻¹] X Y) (a : X) :
    evalWords 1 f (C.value a) = ∑ D : C.disc a,
      (LaurentPolynomial.eval₂ (.id ℤ) 1 (C.coeff D) : ℤ) •
        (List.ofFn fun i => f (C.chord D i)).prod := by
  simp only [value, map_sum, evalWords_smul, word, evalWords_alternatingWord]

/-- The values of a map of algebras on a count, read off those on the letters. -/
theorem DiscCount.evalWords_wordHom_value {Z : Type} (C : DiscCount ℤ[T;T⁻¹] X Z)
    (F : Z → WordAlgebra ℤ[T;T⁻¹] Y) {g : Z → E} {a : X}
    (h : ∀ (D : C.disc a) i, evalWords 1 f (F (C.chord D i)) = g (C.chord D i)) :
    evalWords 1 f (wordHom F (C.value a)) = evalWords 1 g (C.value a) := by
  rw [evalWords_value]
  simp only [value, map_sum, map_smul, evalWords_smul, word, wordHom_alternatingWord,
    evalWords_substMap, h]

/-- A derivation has no value if it has none on the letters. -/
theorem DiscCount.evalWords_wordDer_value (F : DiscCount ℤ[T;T⁻¹] X Y) (deg : Y → ℕ)
    (d : Y → WordAlgebra ℤ[T;T⁻¹] Y) {a : X}
    (h : ∀ (D : F.disc a) i, evalWords 1 f (d (F.chord D i)) = 0) :
    evalWords 1 f (wordDer deg d (F.value a)) = 0 := by
  simp only [value, map_sum, map_smul, evalWords_smul, word, wordDer_alternatingWord]
  refine Finset.sum_eq_zero fun D _ => ?_
  rw [Finset.sum_eq_zero fun j _ => ?_, smul_zero]
  rw [evalWords_substMap, List.prod_eq_zero (List.mem_ofFn.2 ⟨j, ?_⟩), smul_zero]
  rw [Function.update_self, h]

end Eval

section Linear

variable {X Y A : Type} [CommRing A]

/-- The words with one letter, by a function of the letters: the ring map that sends each class to
one and the letter `x` to `φ x` times a number of square zero. -/
def linearWords (φ : Y → A) : WordAlgebra ℤ[T;T⁻¹] Y →+* DualNumber A :=
  evalWords 1 fun x => TrivSqZeroExt.inr (φ x)

/-- A product of numbers of square zero vanishes unless there is one factor. -/
private theorem snd_prod_inr {m : ℕ} (b : Fin m → A) :
    (List.ofFn fun i => (TrivSqZeroExt.inr (b i) : DualNumber A)).prod.snd =
      if h : m = 1 then b ⟨0, by omega⟩ else 0 := by
  match m with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [dif_neg (by omega), List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← mul_assoc, TrivSqZeroExt.inr_mul_inr, zero_mul, TrivSqZeroExt.snd_zero]

namespace DiscCount

variable {C : DiscCount ℤ[T;T⁻¹] X Y} {φ : Y → A} {a : X}

/-- There is no constant part if all words have letters. -/
theorem fst_linearWords_value (h : ∀ D : C.disc a, 0 < C.arity D) :
    (linearWords φ (C.value a)).fst = 0 := by
  have h1 (D : C.disc a) :
      (List.ofFn fun i => (TrivSqZeroExt.inr (φ (C.chord D i)) : DualNumber A)).prod.fst = 0 := by
    refine (map_list_prod (TrivSqZeroExt.fstHom ℤ A A) _).trans (List.prod_eq_zero ?_)
    exact List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, h D⟩, rfl⟩, rfl⟩
  rw [linearWords, evalWords_value]
  refine (map_sum (TrivSqZeroExt.fstHom ℤ A A) _ _).trans (Finset.sum_eq_zero fun D _ => ?_)
  rw [map_zsmul]
  exact (congrArg _ (h1 D)).trans (smul_zero _)

/-- The linear part, as a sum over the discs. -/
theorem snd_linearWords_value : (linearWords φ (C.value a)).snd = ∑ D : C.disc a,
    (LaurentPolynomial.eval₂ (.id ℤ) 1 (C.coeff D) : ℤ) •
      if h : C.arity D = 1 then φ (C.chord D ⟨0, by omega⟩) else 0 := by
  rw [linearWords, evalWords_value]
  refine (map_sum (TrivSqZeroExt.sndHom A A) _ _).trans (Finset.sum_congr rfl fun D _ => ?_)
  rw [map_zsmul]
  exact congrArg _ (snd_prod_inr _)

/-- The linear part comes from the words with one letter. -/
theorem exists_of_snd_linearWords_value (h : (linearWords φ (C.value a)).snd ≠ 0) :
    ∃ D : C.disc a, C.arity D = 1 ∧ ∀ i, φ (C.chord D i) ≠ 0 := by
  rw [snd_linearWords_value] at h
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hD with h1
  · refine ⟨D, h1, fun i => ?_⟩
    rw [show i = ⟨0, by omega⟩ from Fin.ext (by simp; omega)]
    exact right_ne_zero_of_smul hD
  · simp at hD

end DiscCount

namespace DiscKind.Count

variable {𝒟 : DiscKind X Y} {C : 𝒟.Count} {φ : Y → A} {a : X}

/-- The linear part of a count of discs with signs. -/
theorem snd_linearWords_value : (linearWords φ (C.toDiscCount.value a)).snd =
    ∑ i : C.toDiscCount.disc a, (C.sign i : ℤ) •
      if h : 𝒟.arity (C.disc i) = 1 then φ (𝒟.chord (C.disc i) ⟨0, by omega⟩) else 0 := by
  refine DiscCount.snd_linearWords_value.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [show (LaurentPolynomial.eval₂ (.id ℤ) 1 (C.toDiscCount.coeff i) : ℤ) = C.sign i by
    simp [toDiscCount]]
  rfl

/-- The linear part of a count with a leading disc. -/
theorem HasLeadingDisc.eq_zero_of_linearWords {w : Y → ℕ} {y : Y} (h : C.HasLeadingDisc w a y)
    (hφ : ∀ x, w x < w y → φ x = 0) (h0 : (linearWords φ (C.toDiscCount.value a)).snd = 0) :
    φ y = 0 := by
  obtain ⟨i, ⟨hi, hi'⟩, hlt⟩ := h
  rw [snd_linearWords_value] at h0
  replace h0 := (Fintype.sum_eq_single (α := C.toDiscCount.disc a) i fun i' hne => ?_).symm.trans h0
  · rw [dif_pos hi, hi'] at h0
    rcases Int.units_eq_one_or (C.sign i) with h1 | h1 <;> simpa [h1] using h0
  · split_ifs with h1
    · rw [hφ _ (hlt i' hne _), smul_zero]
    · exact smul_zero _

end DiscKind.Count

end Linear

end KnotContact

end
