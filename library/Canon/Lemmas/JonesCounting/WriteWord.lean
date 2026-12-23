import Canon.Lemmas.JonesCounting.Post
import Canon.Lemmas.Complexity.PolyTime.TakeWhile
import Canon.Complexity.Encoding

/-!
# Writing lists of integers, and cutting a word at its last comma, in polynomial time

The words of `Canon/Complexity/Encoding.lean` write an integer as a sign bit and the binary
numeral of its absolute value.  This file computes these words in polynomial time from the
typed list of the absolute values and the signs, the list that the parser `Complexity.intPairs`
reads back:

* `Complexity.polyTime_binaryNat`: the binary numeral of a number.
* `Complexity.polyTime_flatMap_binaryInt`, `Complexity.flatMap_map_natAbs_eq_intListCode`: the
  word `Complexity.intListCode` of a list of integers from the pairs.
* `Complexity.polyTime_flatMap_paddedBinaryInt`,
  `Complexity.flatMap_map_natAbs_eq_paddedIntListCode`: the word with every numeral padded to a
  width given in unary.
* `Complexity.exists_polyTime_strip`: the word of a list of numbers is cut out of a word that
  continues with bits, in polynomial time: it is the word up to its last comma.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The binary numeral of a number is computed in polynomial time. -/
theorem polyTime_binaryNat : PolyTime binaryNat := by
  have hbits : PolyTime fun n : ℕ => (n.bits.map Γ'.bit).reverse :=
    (PolyTime.map (g := fun (_ : ℕ) b => Γ'.bit b)
      ((PolyTime.of_finite Γ'.bit).comp PolyTime.snd') polyTime_bits).reverse
  exact PolyTime.ite (PolyTime.natEq polyTime_id (polyTime_const 0)) (polyTime_const _) hbits

/-- The word of a list of integers is computed in polynomial time from the list of their
absolute values and signs. -/
theorem polyTime_flatMap_binaryInt :
    PolyTime fun l : List (ℕ × Bool) =>
      l.flatMap fun a => Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma] := by
  have hsign : PolyTime fun p : List (ℕ × Bool) × ℕ × Bool => Γ'.bit p.2.2 :=
    (PolyTime.of_finite Γ'.bit).comp (PolyTime.snd'.comp PolyTime.snd')
  have hnum : PolyTime fun p : List (ℕ × Bool) × ℕ × Bool => binaryNat p.2.1 :=
    polyTime_binaryNat.comp (PolyTime.fst'.comp PolyTime.snd')
  exact PolyTime.flatMap
    (g := fun (_ : List (ℕ × Bool)) (a : ℕ × Bool) => Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma])
    ((hsign.cons hnum).append (polyTime_const _)) polyTime_id

/-- The word written from the absolute values and the signs of a list of integers is the word
of the list. -/
theorem flatMap_map_natAbs_eq_intListCode (l : List ℤ) :
    ((l.map fun z : ℤ => (z.natAbs, decide (z < 0))).flatMap fun a : ℕ × Bool =>
      Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma]) = intListCode l := by
  rw [List.flatMap_map]
  rfl

/-- A numeral padded by zeros on the left to a width given in unary. -/
theorem leftpad_length_eq (u : List Unit) (w : List Γ') :
    List.leftpad u.length (Γ'.bit false) w =
      ((u.drop w.length).map fun _ => Γ'.bit false) ++ w := by
  rw [List.leftpad, List.map_const', List.length_drop]

/-- The word of a list of integers with every numeral padded by zeros on the left, to a width
given in unary, is computed in polynomial time from the list of their absolute values and
signs. -/
theorem polyTime_flatMap_paddedBinaryInt :
    PolyTime fun q : List Unit × List (ℕ × Bool) =>
      q.2.flatMap fun a =>
        Γ'.bit a.2 :: List.leftpad q.1.length (Γ'.bit false) (binaryNat a.1) ++ [Γ'.comma] := by
  have hsign : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ × Bool => Γ'.bit p.2.2 :=
    (PolyTime.of_finite Γ'.bit).comp (PolyTime.snd'.comp PolyTime.snd')
  have hnum : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ × Bool => binaryNat p.2.1 :=
    polyTime_binaryNat.comp (PolyTime.fst'.comp PolyTime.snd')
  have hu : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ × Bool => p.1.1 :=
    PolyTime.fst'.comp PolyTime.fst'
  have hpad : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ × Bool =>
      (p.1.1.drop (binaryNat p.2.1).length).map fun _ => Γ'.bit false :=
    PolyTime.map (g := fun (_ : (List Unit × List (ℕ × Bool)) × ℕ × Bool) (_ : Unit) =>
      Γ'.bit false) (polyTime_const _) (PolyTime.drop hnum.length hu)
  have hg : PolyTime fun p : (List Unit × List (ℕ × Bool)) × ℕ × Bool =>
      Γ'.bit p.2.2 :: List.leftpad p.1.1.length (Γ'.bit false) (binaryNat p.2.1) ++
        [Γ'.comma] :=
    ((hsign.cons (hpad.append hnum)).append (polyTime_const _)).congr fun p => by
      rw [leftpad_length_eq]
  exact PolyTime.flatMap
    (g := fun (q : List Unit × List (ℕ × Bool)) (a : ℕ × Bool) =>
      Γ'.bit a.2 :: List.leftpad q.1.length (Γ'.bit false) (binaryNat a.1) ++ [Γ'.comma])
    hg PolyTime.snd'

/-- The padded word written from the absolute values and the signs of a list of integers is the
padded word of the list. -/
theorem flatMap_map_natAbs_eq_paddedIntListCode (w : ℕ) (l : List ℤ) :
    ((l.map fun z : ℤ => (z.natAbs, decide (z < 0))).flatMap fun a : ℕ × Bool =>
      Γ'.bit a.2 :: List.leftpad w (Γ'.bit false) (binaryNat a.1) ++ [Γ'.comma]) =
      paddedIntListCode w l := by
  rw [List.flatMap_map]
  rfl

/-- **The word of a list of numbers is cut out of a longer word in polynomial time.**  There is
a function on words, computed in polynomial time, that gives back the word of a list of numbers
from this word followed by any bits: the word up to its last comma. -/
theorem exists_polyTime_strip :
    ∃ S : List Γ' → List Γ', PolyTime S ∧
      ∀ (l : List ℕ) (bs : List Bool), S (natListCode l ++ bs.map Γ'.bit) = natListCode l := by
  refine ⟨fun w => (w.reverse.dropWhile fun x => !isComma x).reverse, ?_, fun l bs => ?_⟩
  · exact (PolyTime.dropWhile (p := fun (_ : List Γ') x => !isComma x)
      ((PolyTime.of_finite fun x => !isComma x).comp PolyTime.snd')
      (PolyTime.reverse polyTime_id)).reverse
  · have hbits : ∀ x ∈ (bs.map Γ'.bit).reverse, (!isComma x) = true := by
      intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      rfl
    have hcode : ((natListCode l).reverse.dropWhile fun x => !isComma x) =
        (natListCode l).reverse := by
      rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
      · rfl
      · have e : natListCode (l' ++ [a]) = natListCode l' ++ binaryNat a ++ [Γ'.comma] := by
          simp [natListCode]
        rw [List.concat_eq_append, e, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        exact List.dropWhile_cons_of_neg (by simp [isComma])
    beta_reduce
    rw [List.reverse_append, List.dropWhile_append_of_pos hbits, hcode, List.reverse_reverse]

end Complexity
